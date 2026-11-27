# MailLang

A Rocq (Coq) mechanization of **MailLang**, a simplified Erlang-like
language with processes and mailboxes. The development uses
[Iris](https://iris-project.org/) to prove safety properties of
message-passing programs and is structured analogously to Iris'
HeapLang implementation.

## Prerequisites

The only requirement is [Nix](https://nixos.org/download/) with flakes
enabled. The dev shell provides everything else (Coq 9.1, Iris, stdpp,
`coq_makefile`):

```sh
nix develop
```

## Building

From inside the dev shell (or by prefixing with `nix develop -c`):

```sh
make          # build all theories
make clean    # remove build artifacts and the generated Makefile.coq
```

The top-level `Makefile` generates `Makefile.coq` from `_CoqProject`
via `coq_makefile` and forwards all other targets to it, so you can
also build a single file:

```sh
make theories/lang.vo
```

## Interactive development

Start your editor from inside the dev shell so it picks up Coq and the
Iris libraries, e.g.:

```sh
nix develop -c code .      # VS Code with VsCoq
nix develop -c emacs .     # Emacs with Proof General
```

Editors read the logical path mapping (`-Q theories MailLang`) from
`_CoqProject`. Build the development once first so that the `.vo`
files of dependencies are available.

## Project structure

The files mirror the HeapLang development:

| File | Contents |
|---|---|
| `theories/lang.v` | Syntax and operational semantics. Expressions are *processes* (a pid paired with an expression); values are atoms, pids, pairs, and closures. |
| `theories/metatheory.v` | Purely operational metatheory (substitution lemmas etc.). |
| `theories/notation.v` | HeapLang-style notation for writing MailLang programs. |
| `theories/lifting.v` | Lifting lemmas: weakest-precondition rules for the primitive constructs (spawn, send, try-receive). |
| `theories/proofmode.v` | Iris proof-mode integration (tactics for symbolic execution). |
| `theories/derived_laws.v` | Derived program-logic rules (e.g. for the blocking receive). |
| `theories/proof.v` | Verification of the running example from the thesis: a spawned receiver that is safe because it only ever receives the atom `a`. |
| `theories/adequacy.v` | Adequacy: a WP proof against the mailbox ghost state yields a safety statement about the operational semantics alone (no reachable process is stuck). |

## Language overview

- A process is a pid paired with an expression; evaluation contexts
  act on the expression only, giving every expression its "self".
- Functions are recursive closures of arity 0 or 1; `let` is a derived
  form (a beta redex).
- Every value is a message: atoms, pids, pairs `{v1, v2}`, closures.
- `TryRec` (try-receive) is atomic and returns `{ok, μ}` on success or
  the atom `none` on failure; the blocking `recv` is a derived
  busy-wait loop. Patterns are nested and linear by convention.
- `spawn(v)` requires a nullary closure `v`; the child runs `v()`.
  Sending to a non-pid (e.g. an atom) is stuck — i.e. unsafe, which is
  exactly what the safety proofs rule out.
