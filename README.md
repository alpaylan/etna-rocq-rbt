# etna-rocq-rbt

RBT property-based testing workload for
[Etna](https://github.com/alpaylan/etna-cli) (Rocq/Coq).

## Usage

```
etna experiment create my-exp
etna workload add https://github.com/alpaylan/etna-rocq-rbt
```

## Counterexamples and seeds

A `solve` run that finds a bug reports its `counterexample` as one case, in
the format of the `witnesses` in `etna.toml`: the property's arguments in a
list, `((T B E 2 1 E) 0 2 0)`. The `test` capability
(`Replay.native <inputs-file> <property>`) reads cases in that format, `E` or
`(E)` for the empty tree and `B` or `(B)` for a colour (the samplers and
QuickChick print the latter), and runs the property over them. Keys and values
are integers, negative ones included.

`--seed N` after the property name seeds QuickChick's random state, so the
same seed reproduces the same trial. It works for the three generator
strategies and for `TypeBasedFuzzer`.
