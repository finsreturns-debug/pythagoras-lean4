# Pythagoras in Lean 4

A machine-checked proof of the Pythagorean theorem for right triangles in the real
plane, together with a plain-English reading of the proof and a short introduction
to Lean.

Everything below was checked before publication:

- Lean version: 4.36.0 (`lean --version` prints `Lean (version 4.36.0, x86_64-unknown-linux-gnu)`)
- Mathlib version: `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- Exact commands:

```bash
lake update
lake exe cache get
lake build
```

The build finishes with `Build completed successfully`. There is no `sorry`, there is
no `admit`, and the file declares no new axioms. `#print axioms` on the two main
theorems reports only the three standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`.

## 1. The statement and the proof

The file `Pythagorean.lean` contains three items.

`sqdist` is the squared Euclidean distance between two points of the plane. Working
with squared distances avoids square roots entirely, which is the usual trick in
geometry proofs and also what makes the algebra go through in Lean.

`RightAngleAt` is the geometric hypothesis. A triangle `A B C` has a right angle at
`B` when the dot product of the vectors from `B` to `A` and from `B` to `C` is zero.
That is the coordinate form of perpendicularity.

`sq_add_sq_expansion` is the algebraic engine. Expanding `(x + u)^2 + (y + v)^2`
gives the sum of the separate squares plus a cross term `2 * (x * u + y * v)`.

`pythagoras_vectors` is the vector form. If the dot product of `(x, y)` and `(u, v)`
is zero, the squared length of the sum equals the sum of the squared lengths.

`pythagoras_triangle` is the school form. For a right triangle `A B C` with the right
angle at `B`, the squared hypotenuse `AC` equals the squared leg `AB` plus the
squared leg `BC`.

## 2. How the proof works, step by step

The proof of `pythagoras_triangle` is a translation argument followed by one
computation. Each step below names the Lean line that performs it.

Step 1, translate the triangle so that the right angle sits at the origin. The four
`set` lines introduce `x = a₁ - b₁`, `y = a₂ - b₂`, `u = c₁ - b₁` and `v = c₂ - b₂`.
After this shift, `A` is at `(x, y)`, `C` is at `(u, v)` and `B` is at `(0, 0)`.
Distances do not change under translation, so this loses nothing.

Step 2, restate the right angle in the shifted coordinates. The hypothesis `hdot`
says `x * u + y * v = 0`, which is the same dot product condition as before, only
written with the shifted vectors.

Step 3, write the three squared side lengths. `hAB` gives the squared leg `AB` as
`x^2 + y^2`, `hBC` gives the squared leg `BC` as `u^2 + v^2`, and `hAC` gives the
squared hypotenuse as `(x - u)^2 + (y - v)^2`. Each of the three is proved by
unfolding `sqdist` and simplifying with the definitions of `x`, `y`, `u` and `v`.

Step 4, feed the right angle into the vector form. The hypotenuse is the sum of the
vector `(x, y)` and the vector `(-u, -v)`. Flipping both coordinates preserves
perpendicularity, so `hperp` derives `x * (-u) + y * (-v) = 0` from `hdot` by
linear arithmetic. The theorem `pythagoras_vectors` then applies and yields
`(x - u)^2 + (y - v)^2 = (x^2 + y^2) + (u^2 + v^2)`.

Step 5, conclude. That equation is exactly the goal after Step 3, so the proof
closes.

The proof of `pythagoras_vectors` is where the geometric content becomes algebra.
The lemma `sq_add_sq_expansion` expands the two squares and exposes the cross term.
Rewriting with the perpendicularity hypothesis kills that cross term, since it is
twice the dot product. What remains is the sum of the two squared lengths. This is
the whole theorem: Pythagoras says that for perpendicular sides the cross term
vanishes, and the cross term vanishes precisely because there is a right angle.

The remaining tactics are bookkeeping. `ring` proves polynomial identities over the
reals by normalising both sides, `rw` replaces a term by an equal term, `unfold`
opens a definition, and `simpa` simplifies a goal and then closes it. No step hides
anything: every use of `ring` is an ordinary algebraic identity that can be checked
by hand.

## 3. What Lean is, for a beginner

Lean is a programming language and an interactive proof assistant. You write
mathematical statements and proofs as text, and a program called the kernel checks
that the proof really establishes the statement. If the kernel accepts the file, the
theorem is proved, from the definitions and the axioms that Lean itself relies on.
There is no step where a human has to be trusted.

The central idea is the correspondence between propositions and types. In Lean, a
statement like `a + b = b + a` is a type, and a proof of it is an element of that
type. Proving a theorem means constructing such an element. A function type
`P → Q` is therefore read as the implication from `P` to `Q`: give me a proof of `P`
and I return a proof of `Q`. This is the Curry-Howard correspondence, and it is why
the same language can express both programs and proofs.

Tactics are the practical way to build those proofs. Instead of writing a proof term
in one go, you work backwards from the goal. A tactic such as `intro h` assumes the
hypothesis `h` and leaves the conclusion as the new goal. A tactic such as `ring`
takes a goal that is a polynomial identity and closes it. Lean shows the remaining
goals after every step, which is what makes it interactive: you see exactly what is
still missing.

The kernel is the small trusted core of Lean. Everything else, including every
tactic, only produces proof terms, and the kernel independently verifies those
terms. A buggy tactic can therefore fail to prove something, but it cannot prove
something false. The check is cheap because proof terms are designed to be checked
linearly.

Mathlib is the main library of mathematics for Lean, written by a large community
and covering algebra, analysis, topology, number theory and much more. It is pulled
in as a dependency in `lakefile.toml`. Our proof uses only elementary real
arithmetic from Mathlib: the real numbers, powers, the ring tactic and basic
simplification. Mathlib also supplies the tooling that precompiles its own files,
which is why `lake exe cache get` downloads a prepared build instead of spending
hours compiling the library locally.

## 4. Where Lean is used beyond this example

Research mathematics. Large formalisation projects rebuild substantial parts of
modern mathematics in Lean, including the Liquid Tensor Experiment and the
Polynomial Freiman Ruzsa project, so that results can be checked by machine and
reused by others.

Software and hardware verification. Lean is used to prove properties of programs and
of hardware designs, and projects such as Lean's own compiler work aim at verified
toolchains. The same kernel checking applies: the specification is a type, the
implementation is proved to inhabit it.

Cryptography. Proofs of security properties of protocols and of the correctness of
arithmetic implementations are a natural target, since errors there are expensive
and subtle.

Automated and AI theorem proving. Lean is a common benchmark and training
environment for machine learning systems that search for proofs, because a proof
either compiles or does not, which gives a clean signal with no human grading.

Teaching. A proof assistant makes the structure of a proof explicit: assumptions,
intermediate claims and the exact use of hypotheses. Students can experiment and get
immediate feedback about whether an argument is complete, which is difficult to
obtain on paper.

## Repository layout

- `Pythagorean.lean`: the definitions, the algebraic lemma and the two theorems.
- `lakefile.toml`: project configuration, pinning Mathlib to `v4.36.0`.
- `lean-toolchain`: the Lean version, `leanprover/lean4:v4.36.0`.

## Note on authorship

The Lean development, the explanation of the proof and the introduction to Lean were
written for this submission, and the whole file was compiled and checked as
described above before it was published.
