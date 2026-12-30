#!/usr/bin/env python3
"""Independent checker for a finite FLew_set + PL sequent derivation of ⇒ 0.

Usage: python3 check_proof.py [proof.json]
Only the Python standard library is used. No generator or algebraic oracle is
imported. All references are zero-based. In particular ctx is a *multiset*,
encoded by a sorted list with repeats. Node IDs used twice give two copies of
the premise derivation, not a contraction of two assumptions.
"""
import argparse
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path


class Invalid(ValueError):
    """The proof certificate is ill-formed or a local inference fails."""


def require(truth, reason):
    if not truth:
        raise Invalid(reason)


def index(x, limit):
    # Python treats True and False as integers for many operations.
    require(type(x) is int and 0 <= x < limit, f"invalid reference {x!r}, limit {limit}")
    return x


# Each argument after the tag is an earlier expression ID, except var and b.
SIGNATURE = {
    "set": ("T", "F"), "all": ("F", "F"),
    "in": ("F", "TT"), "zero": ("F", ""),
    "mul": ("F", "FF"), "imp": ("F", "FF"),
    "and": ("F", "FF"), "or": ("F", "FF"),
}


class Syntax:
    def __init__(self, expr):
        require(type(expr) is list, "expr must be an array")
        self.expr = expr
        self.sort, self.need, self.free = [], [], []
        seen = set()
        for i, raw in enumerate(expr):
            try:
                require(type(raw) is list and raw and type(raw[0]) is str, "malformed expression")
                tag, *args = raw
                if tag == "var":
                    require(len(args) == 1 and type(args[0]) is str, "malformed free variable")
                    sort, need, free = "T", 0, frozenset([args[0]])
                elif tag == "b":
                    require(len(args) == 1 and type(args[0]) is int and args[0] >= 0,
                            "malformed bound variable")
                    sort, need, free = "T", args[0] + 1, frozenset()
                else:
                    require(tag in SIGNATURE, f"unknown expression tag {tag!r}")
                    sort, types = SIGNATURE[tag]
                    require(len(args) == len(types), "wrong number of arguments")
                    for child, expected in zip(args, types):
                        require(self.sort[index(child, i)] == expected, "wrong child sort")
                    need = max((self.need[j] for j in args), default=0)
                    if tag in ("all", "set"):
                        need = max(0, need - 1)
                    free = frozenset().union(*(self.free[j] for j in args))
                # Hash-consing makes equality of IDs equivalent to syntactic
                # identity (including alpha-equivalence of binder names).
                require(tuple(raw) not in seen, "duplicate expression")
                seen.add(tuple(raw))
                self.sort.append(sort)
                self.need.append(need)  # number of surrounding binders needed
                self.free.append(free)
            except Invalid as error:
                raise Invalid(f"expr[{i}]: {error}") from error

    def root(self, i, sort):
        index(i, len(self.expr))
        require(self.sort[i] == sort, f"wrong sort at expr[{i}]")
        require(self.need[i] == 0, f"dangling de Bruijn index at expr[{i}]")

    def parts(self, i, tag):
        require(i is not None and self.expr[i][0] == tag, f"expected {tag} at expr[{i}]")
        return self.expr[i][1:]

    def is_instance(self, body, term, target):
        """Check target = body[term/0], descending through both binder kinds.

        body is obtained from a locally closed binder and term is locally
        closed. Free variables are named, so inserting term under more binders
        cannot capture them. There are no bound indices outside the opened
        binder that need renumbering.
        """
        self.root(term, "T")

        @lru_cache(maxsize=None)
        def matches(src, dst, depth):
            if self.need[src] <= depth:
                return src == dst  # independent of the binder being opened
            op, *args = self.expr[src]
            if op == "b":
                return args[0] == depth and dst == term
            if self.expr[dst][0] != op:
                return False
            d = depth + int(op in ("all", "set"))
            return all(matches(a, b, d) for a, b in zip(args, self.expr[dst][1:]))

        return matches(body, target, 0)


def drop(ctx, item):
    require(item in ctx, f"missing occurrence of expr[{item}]")
    result = ctx.copy()
    result.remove(item)  # exactly one occurrence
    return result


ARITY = {
    "id": 0, "PL": 0, "zeroL": 0,
    "WL": 1, "WR": 1, "impR": 1, "mulL": 1,
    "andL1": 1, "andL2": 1, "orR1": 1, "orR2": 1,
    "allR": 1, "allL": 1, "inR": 1, "inL": 1,
    "cut": 2, "impL": 2, "mulR": 2, "andR": 2, "orL": 2,
}


def check_node(s, nodes, i):
    node = nodes[i]
    require(type(node) is dict and {"ctx", "out", "pre", "rule"} <= node.keys(),
            "malformed node")
    rule = node["rule"]
    require(type(rule) is str and rule in ARITY, f"unknown rule {rule!r}")
    pre = node["pre"]
    require(type(pre) is list and len(pre) == ARITY[rule], "wrong premise count")
    for j in pre:
        index(j, i)
    ctx, out, arg = node["ctx"], node["out"], node.get("arg")
    require(type(ctx) is list, "context is not an array")
    for f in ctx:
        s.root(f, "F")
    require(sorted(ctx) == ctx, "context is not sorted")
    if out is not None:
        s.root(out, "F")
    if rule in ("mulL", "impL", "orL", "andL1", "andL2", "inL"):
        s.root(arg, "F")
    if rule in ("allR", "allL"):
        s.root(arg, "T")
    if pre:
        a, x = nodes[pre[0]]["ctx"], nodes[pre[0]]["out"]
    if len(pre) == 2:
        b, y = nodes[pre[1]]["ctx"], nodes[pre[1]]["out"]

    if rule == "id":
        return ctx == [out]
    if rule == "PL":
        p, q = s.parts(out, "or")
        u, v = s.parts(p, "imp")
        return ctx == [] and s.parts(q, "imp") == [v, u]
    if rule == "zeroL":
        return out is None and len(ctx) == 1 and s.expr[ctx[0]] == ["zero"]
    if rule == "WR":
        return x is None and out is not None and ctx == a
    if rule == "WL":
        return x == out and not (Counter(a) - Counter(ctx))
    if rule == "cut":
        return x is not None and out == y and ctx == sorted(a + drop(b, x))
    if rule == "impL":
        u, v = s.parts(arg, "imp")
        return x == u and y == out and ctx == sorted(a + drop(b, v) + [arg])
    if rule == "impR":
        u, v = s.parts(out, "imp")
        return x == v and a == sorted(ctx + [u])
    if rule == "mulL":
        u, v = s.parts(arg, "mul")
        return x == out and a == sorted(drop(ctx, arg) + [u, v])
    if rule == "mulR":
        return [x, y] == s.parts(out, "mul") and ctx == sorted(a + b)
    if rule in ("andL1", "andL2"):
        u = s.parts(arg, "and")[int(rule[-1]) - 1]
        return x == out and a == sorted(drop(ctx, arg) + [u])
    if rule == "andR":
        return ctx == a == b and [x, y] == s.parts(out, "and")
    if rule == "orL":
        u, v = s.parts(arg, "or")
        rest = drop(ctx, arg)
        return x == y == out and a == sorted(rest + [u]) and b == sorted(rest + [v])
    if rule in ("orR1", "orR2"):
        return ctx == a and x == s.parts(out, "or")[int(rule[-1]) - 1]
    if rule == "allR":
        name, = s.parts(arg, "var")
        body, = s.parts(out, "all")
        require(all(name not in s.free[f] for f in ctx + [out]),
                "eigenvariable free in conclusion")
        return x is not None and a == ctx and s.is_instance(body, arg, x)
    if rule == "allL":
        # Infer the principal occurrence by trying each universal formula.
        # This also handles coinciding formulas and repeated hypotheses.
        if x != out or len(a) != len(ctx):
            return False
        for principal in set(ctx):
            if s.expr[principal][0] == "all":
                rest = Counter(a)
                rest.subtract(drop(ctx, principal))
                if min(rest.values()) >= 0:
                    instance, = rest.elements()
                    if s.is_instance(s.expr[principal][1], arg, instance):
                        return True
        return False
    if rule == "inL":
        term, abstraction = s.parts(arg, "in")
        body, = s.parts(abstraction, "set")
        if x != out or len(a) != len(ctx):
            return False
        rest = Counter(a)
        rest.subtract(drop(ctx, arg))
        if min(rest.values()) < 0:
            return False
        instance, = rest.elements()
        return s.is_instance(body, term, instance)
    if rule == "inR":
        term, abstraction = s.parts(out, "in")
        body, = s.parts(abstraction, "set")
        return x is not None and ctx == a and s.is_instance(body, term, x)
    raise Invalid("unimplemented rule")


def check(data):
    require(type(data) is dict and {"expr", "nodes", "root"} <= data.keys(),
            "incomplete proof certificate")
    s = Syntax(data["expr"])
    nodes = data["nodes"]
    require(type(nodes) is list, "nodes is not an array")
    root = index(data["root"], len(nodes))
    sizes, heights = [], []
    for i, node in enumerate(nodes):
        try:
            require(check_node(s, nodes, i), "incorrect local inference")
        except Invalid as error:
            rule = node.get("rule") if type(node) is dict else "?"
            raise Invalid(f"nodes[{i}] ({rule}): {error}") from error
        sizes.append(1 + sum(sizes[j] for j in node["pre"]))
        heights.append(1 + max((heights[j] for j in node["pre"]), default=0))
    require(nodes[root]["ctx"] == [] and nodes[root]["out"] is not None
            and s.expr[nodes[root]["out"]] == ["zero"], "root must be ⇒ 0")
    seen = {root}
    for i in range(root, -1, -1):
        if i in seen:
            seen.update(nodes[i]["pre"])
    return {"nodes_checked": len(nodes), "reachable": len(seen),
            "expanded_nodes": sizes[root], "height_in_nodes": heights[root],
            "rules_reachable": dict(sorted(Counter(nodes[i]["rule"] for i in seen).items()))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=Path("proof.json"))
    args = parser.parse_args()
    try:
        result = check(json.loads(args.certificate.read_text(encoding="utf-8")))
    except (OSError, ValueError) as error:
        parser.exit(1, f"REJECT: {error}\n")
    print("ACCEPT: ⇒ 0")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
