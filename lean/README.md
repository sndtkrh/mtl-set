# MTL_set の矛盾の導出

[English instructions](#english)

`MTLSet/Calculus.lean` が推論規則を定義し、`MTLSet/Short/Finish.lean` が
左辺が空のシークエント `⇒ 0` の導出木を構成する。
`MTLSet/Contradiction.lean` の定理 `MTLSet.contradiction : Provable .zero`
は、この規則系で 0 が証明可能であることを述べる。

## Lean で検証する

Lean と Lake を使える環境で、このファイルがあるディレクトリに移動し、
次のコマンドを実行する。Lean のバージョンは `lean-toolchain` で
指定する。外部パッケージは使用しない。

```sh
lake build
lake test
lake env leanchecker -v --fresh MTLSet
```

## 証明木を数えて照合する

ビルド後、次の手順で節点を数え、証明書を書き出す。
最後の行では Python 3 の標準ライブラリだけを使い、各推論と結論を照合する。

```sh
lake env lean Count.lean
lake env lean --run Export.lean
python3 check_proof.py .lake/short-raw.json
```

`Count.lean` は全展開した証明木について、交換以外の節点数と交換の節点数をこの順に出力する。
証明書では左辺の並びを区別せず、交換を省いて同じ部分木を共有する。
照合に成功すると `ACCEPT: ⇒ 0` と表示される。

## English

`MTLSet/Calculus.lean` defines the inference rules of MTL_set.
`MTLSet/Short/Finish.lean` constructs a derivation of `⇒ 0` from no assumptions.
The theorem `MTLSet.contradiction : Provable .zero` in
`MTLSet/Contradiction.lean` states that 0 is provable in this calculus.

### Verify the proof in Lean

With Lean and Lake installed, run these commands in the directory containing
this README. The file `lean-toolchain` specifies the Lean version.
The project uses no external packages.

```sh
lake build
lake test
lake env leanchecker -v --fresh MTLSet
```

### Count nodes and check the proof tree

After building, run the following commands to count nodes, export the proof
certificate, and check each inference and the conclusion. The checker uses
only the Python 3 standard library.

```sh
lake env lean Count.lean
lake env lean --run Export.lean
python3 check_proof.py .lake/short-raw.json
```

`Count.lean` returns a pair. The first number counts all nodes in the expanded
tree except exchange steps. The second counts exchange steps. The certificate
ignores the order of assumptions, omits exchange, and stores identical subtrees
once. A successful check prints `ACCEPT: ⇒ 0`.
