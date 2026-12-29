# Reading Lean

The Lean syntax and tactics that the pages rely on, explained once. It assumes you know the math and nothing about Lean. It covers what the pages written so far use.

## How a proof works

Lean checks proofs. Every statement is written out formally, and every proof must be complete enough for Lean to verify each step.

A proof can be written in two styles.

- **Directly**, by naming the fact that proves the statement: `theorem ... : statement := some_earlier_fact a b`.
- **With tactics**, after the word `by`. A tactic is a command. At each moment there is a **goal** (what remains to be shown) and a list of known facts and objects. Each tactic changes one or the other until nothing is left to show.

Indentation matters: indented lines belong to the line above them that opened a block.

## Comments

| Lean | Meaning |
| --- | --- |
| `-- text` | comment to the end of the line |
| `/- text -/` | comment, possibly over several lines |
| `/-- text -/` | documentation of the declaration that follows |
| `/-! text -/` | a note or section heading in the middle of a file |

None of them affects what is proved.

## Organising a file

| Lean | Meaning |
| --- | --- |
| `import A.B.C` | load another file, and everything it imports |
| `namespace N` … `end N` | everything declared in between gets the prefix `N.`; inside, the prefix can be left off |
| `open scoped X` | switch on the special notation belonging to `X` |
| `variable {F : Type} [OrderedField F]` | every later theorem that mentions `F` gets these assumptions, without repeating them |

## Declarations

| Lean | Meaning |
| --- | --- |
| `theorem name ... : statement := proof` | a proved statement |
| `def name ... : type := value` | a definition |
| `noncomputable def` | a definition that Lean cannot run as a program, usually because it makes a choice that no algorithm makes |
| `structure` | a new kind of object made of named parts, such as a point with an `x` and a `y` |
| `class` | a structure that Lean looks up by itself, used for things like "R is a commutative ring" |
| `instance` | registers that a particular type has such a structure, so that Lean finds it |

## Names and brackets

In `theorem t {R : Type} [CommRing R] (a b : R) (h : a = b) : ...`:

- `(a b : R)` are **explicit** inputs: whoever uses `t` writes them.
- `{R : Type}` is **implicit**: Lean works it out from the other inputs.
- `[CommRing R]` is found by Lean among the registered instances.
- `(h : a = b)` is a **hypothesis**, with the name `h`.
- After the last `:` comes the statement being proved.

`(x : T)` can also mean "x, regarded as an element of T": `(0 : F)` is the zero of F, and `(1 : F)` its one.

`Type` is the type of all the ordinary sets of objects, so `R : Type` reads "R is a set". `Type*` means the same at any size.

A theorem is used like a function: `t a b h` is the conclusion of `t` for those inputs. An underscore `_` asks Lean to fill in that input. `(a := x)` sets the input called `a` by name.

## Logic

| Lean | Meaning |
| --- | --- |
| `∀ x : R, ...` | for every x in R |
| `P → Q` | if P then Q; also a function from P to Q |
| `P → Q → R` | if P and Q, then R |
| `P ↔ Q` | P if and only if Q |
| `P ∧ Q`, `P ∨ Q`, `¬ P` | and, or, not |
| `a ≠ b` | a is not equal to b |
| `x.symm`, `Ne.symm h` | an equation or "≠" with its sides swapped |
| `h.1`, `h.2` | the first and second half of an "and" |
| `h.mp`, `h.mpr` | for `h : P ↔ Q`, the direction P → Q and the direction Q → P |
| `⟨x, y⟩` | builds an object from its parts, such as both halves of an "and" |
| `Or.inl p`, `Or.inr q` | proves "P or Q" by proving the left or the right side |
| `fun x => ...` | the function that sends x to …; also how to prove "if" and "for every" |
| `(· + ·)`, `(c + ·)` | the dot marks a gap: "the addition function", "the function adding c" |
| `congrArg f h` | applies the function f to both sides of the equation `h` |
| `rfl` | the proof that something equals itself |

A proof of `a ≠ b` is a function that takes a proof of `a = b` and produces a contradiction. That is why such proofs often read `fun e => ...`: "suppose `e : a = b`; then …".

## Tactics

| Lean | What it does |
| --- | --- |
| `exact p` | the goal is exactly what `p` proves |
| `rw [h]` | rewrite: replace the left side of the equation `h` by its right side in the goal. Several equations in the brackets are applied one after another. If the goal becomes `x = x`, it is closed |
| `rw [← h]` | rewrite from right to left |
| `rw [h] at k` | rewrite inside the known fact `k` instead of the goal |
| `rwa [h] at k` | rewrite `k`, then use it to finish the goal |
| `rwa [h]` | rewrite the goal, then finish with a known fact |
| `simp only [h, ...]` | rewrite with these equations as often as possible, anywhere in the goal |
| `simpa only [h, ...] using k` | simplify both the goal and `k` this way, then finish with `k` |
| `apply t` | the goal follows from theorem `t`; what `t` needs becomes the new goal |
| `refine p` | like `exact`, but each `?_` in `p` is left as a new goal |
| `have name : statement := proof` | prove an intermediate fact and keep it |
| `have name := proof` | the same, letting Lean read off the statement |
| `show statement` | restate the goal in another form that means the same by definition |
| `intro x`, `intros` | "let x be given", or "assume …" |
| `cases h with \| inl a => ... \| inr b => ...` | split an "or" into its two cases |
| `by_cases h : P` | split into the case where P holds and the case where it does not |
| `·` | starts the proof of the next goal |
| `calc` | a chain of equalities, each step with its own proof; `_` stands for the previous right side |
| `ac_rfl` | proves an equation whose sides differ only in the order and bracketing of sums or products |
| `decide` | proves a statement by computing whether it is true |
| `abel` | (Mathlib) proves identities that hold in every commutative group, such as rearrangements of sums and differences |
| `ring` | (Mathlib) proves identities that hold in every commutative ring |

A general law such as x + 0 = x, used with `rw`, is applied to the first place it fits and to exact copies of that place. To use it somewhere else, it has to be named again, which is why a proof may list the same law twice or three times.
