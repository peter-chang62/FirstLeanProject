# Reading Lean

The Lean syntax and tactics that the pages rely on, explained once. It assumes you know the math and nothing about Lean. It covers what the pages use.

## How a proof works

Lean checks proofs. Every statement is written out formally, and every proof must be complete enough for Lean to verify each step.

A proof can be written in two styles.

- **Directly**, by naming the fact that proves the statement: `theorem ... : statement := some_earlier_fact a b`.
- **With tactics**, after the word `by`. A tactic is a command. At each moment there is a **goal** (what remains to be shown) and a list of known facts and objects. Each tactic changes one or the other until nothing is left to show.

The two mix: `(by ...)` inside a larger expression is a proof by tactics, written on the spot. `show P by ...` does the same and says first what is being proved.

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
| `open N` | names in `N` can be written without the prefix |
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
| `structure S where`, then lines `name : type` | the parts of an `S`. A part can be a statement, and then every `S` comes with a proof of it |
| `def x : S where` or `instance ... : S where`, then lines `name := value` | builds one `S`, part by part |
| `def f : Nat → T`, then lines `\| 0 => ...` and `\| n + 1 => ...` | a definition by cases on the input |
| `private` | the name can be used only in its own file |
| `scoped instance` | an instance that is in force only inside its namespace, or where that namespace is opened |
| `inferInstance` | "the instance that Lean already knows" |

## Names and brackets

In `theorem t {R : Type} [CommRing R] (a b : R) (h : a = b) : ...`:

- `(a b : R)` are **explicit** inputs: whoever uses `t` writes them.
- `{R : Type}` is **implicit**: Lean works it out from the other inputs.
- `[CommRing R]` is found by Lean among the registered instances.
- `(h : a = b)` is a **hypothesis**, with the name `h`.
- After the last `:` comes the statement being proved.

`(x : T)` can also mean "x, regarded as an element of T": `(0 : F)` is the zero of F, and `(1 : F)` its one.

`Type` is the type of all the ordinary sets of objects, so `R : Type` reads "R is a set". `Type*` means the same at any size.

`Prop` is the type of statements. So `def P (x : T) : Prop := ...` defines a property of x, and `def E (a b : T) : Prop := ...` a relation between a and b.

A theorem is used like a function: `t a b h` is the conclusion of `t` for those inputs. An underscore `_` asks Lean to fill in that input. `(a := x)` sets the input called `a` by name.

In `fun n _ => ...`, an underscore stands for an input that the proof does not use. A name that starts with an underscore, such as `_h`, says the same of a named input.

Braces can also appear inside a statement: in `∀ {x y : F}, ...`, Lean works out x and y when the fact is used.

An apostrophe is just part of a name: `a'` is a second a, and `A'O'` is the name of a fact about A' and O'.

A name with a dot can be written after the object it is about: for `hf : IsCauchy f`, `hf.bounded` means `IsCauchy.bounded hf`. The same notation gets a named part of an object, as in `a.seq`.

## Numbers and sequences

| Lean | Meaning |
| --- | --- |
| `Nat`, `Int`, `Rat` | the natural numbers 0, 1, 2, …, the integers, and the rationals |
| `f : Nat → Rat` | a sequence of rationals; `f n` is its n-th term |
| `(n : Rat)`, `↑n` | the number n, regarded as a rational |
| `x⁻¹` | the inverse of x; for Lean's rationals, 0⁻¹ = 0 |
| `q.abs` | the absolute value of the rational q |
| `abs x` | the absolute value in [our ordered fields](Algebra/AbsoluteValue.md) |
| `q.ceil` | q rounded up to an integer |
| `k.toNat` | the integer k as a natural number; 0 if k is negative |
| `max a b` | the larger of a and b |

## Logic

| Lean | Meaning |
| --- | --- |
| `∀ x : R, ...` | for every x in R |
| `∃ x, P` | there is an x for which P holds; `∃ m n, ...` and `∀ m n, ...` take several at once |
| `P → Q` | if P then Q; also a function from P to Q |
| `P → Q → R` | if P and Q, then R |
| `P ↔ Q` | P if and only if Q |
| `P ∧ Q`, `P ∨ Q`, `¬ P` | and, or, not |
| `a ≠ b` | a is not equal to b |
| `x.symm`, `Ne.symm h` | an equation or "≠" with its sides swapped |
| `h.1`, `h.2` | the first and second half of an "and". They chain: `h.1.2` is the second half of the first half |
| `h.mp`, `h.mpr` | for `h : P ↔ Q`, the direction P → Q and the direction Q → P |
| `⟨x, y⟩` | builds an object from its parts, such as both halves of an "and", or a witness x for "there exists" and the proof that it works |
| `Or.inl p`, `Or.inr q` | proves "P or Q" by proving the left or the right side |
| `fun x => ...` | the function that sends x to …; also how to prove "if" and "for every" |
| `(· + ·)`, `(c + ·)` | the dot marks a gap: "the addition function", "the function adding c" |
| `congrArg f h` | applies the function f to both sides of the equation `h` |
| `rfl` | the proof that something equals itself |
| `p.trans q` | from a = b (`p`) and b = c (`q`), the equation a = c |
| `absurd h h'` | from a fact `h` and its negation `h'`, anything follows |
| `funext` | two functions are equal if they agree at every input |
| `propext` | two statements that imply each other are equal |

A proof of `a ≠ b` is a function that takes a proof of `a = b` and produces a contradiction. That is why such proofs often read `fun e => ...`: "suppose `e : a = b`; then …".

## Quotients

A *quotient* is the set of equivalence classes of a type under an equivalence relation.

| Lean | Meaning |
| --- | --- |
| `Setoid X` | an equivalence relation on X, with the proof that it is one |
| `Quotient s` | the set of classes, for the setoid `s` |
| `Quotient.mk s a` | the class of `a` |
| `Quotient.sound h` | if a and b are related (`h`), their classes are equal |
| `Quotient.exact h` | if the classes of a and b are equal (`h`), a and b are related |
| `Quotient.lift f p` | defines a function of a class by `f` of a representative; `p` proves that related representatives give the same value |
| `Quotient.lift₂` | the same for a function of two classes |
| `Quotient.inductionOn x f` | to prove something about a class `x`, prove it (`f`) for the class of any element |
| `Quotient.inductionOn₂`, `₃` | the same for two or three classes at once |

## Choosing, and arguing by cases

Lean does not by default assume that every statement can be decided, or that an object can be picked out of a mere statement that one exists. These allow it.

| Lean | Meaning |
| --- | --- |
| `Classical.choose h` | for `h : ∃ x, P x`, some x with the property |
| `Classical.choose_spec h` | the proof that this x has the property |
| `Classical.byContradiction` | to prove P, assume not P and derive a contradiction |
| `open Classical in` | allows a case distinction on a statement that cannot be decided by computation |
| `if h : P then x else y` | x if P holds, y if not; `h` names the assumption in each branch |
| `dite_eq_left`, `dite_eq_right` | such an expression equals its first branch when P holds, and its second when P fails |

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
| `unfold f` | replace `f` by its definition, in the goal or `at` a known fact |
| `generalize e = x at h` | give the expression `e` a new name `x` in the facts `h` and in the goal, forgetting what it was |
| `at h k ⊢` | do the tactic in the facts `h` and `k`, and in the goal, which is written `⊢` |
| `constructor` | split a goal "P if and only if Q" into its two directions |
| `refine p` | like `exact`, but each `?_` in `p` is left as a new goal |
| `have name : statement := proof` | prove an intermediate fact and keep it |
| `have name := proof` | the same, letting Lean read off the statement |
| `have := proof`, `have : statement := proof` | the same without a name; the fact is then called `this` |
| `show statement` | restate the goal in another form that means the same by definition |
| `intro x`, `intros` | "let x be given", or "assume …"; `intro ⟨a, b⟩` also takes the parts out |
| `rintro ⟨x, hx⟩` | like `intro` with the parts taken out, to any depth |
| `revert h` | the reverse of `intro`: move a known fact back into the goal |
| `let name := value` | give a value a name inside a proof |
| `obtain ⟨x, hx⟩ := h` | take the parts out of `h`, such as the x that exists and its property |
| `rfl`, `-` or `_` in such a pattern | `rfl`: the part is an equation, use it at once to replace a variable. `-`: throw the part away. `_`: a part that is not used |
| `subst h` | use an equation `h` for a variable to replace that variable everywhere |
| `cases h with \| inl a => ... \| inr b => ...` | split an "or" into its two cases |
| `cases A` | on an object made of parts, such as a point, replace it by its parts |
| `by_cases h : P` | split into the case where P holds and the case where it does not |
| `rcases k with h \| h \| h` | split into several cases at once |
| `induction n with \| zero => ... \| succ n ih => ...` | proof by induction; `ih` is the induction hypothesis |
| `split`, `split at h` | split into the cases of an "if … then … else" in the goal, or in `h` |
| `next h => ...` | work on the next goal, naming its new assumption `h` |
| `t <;> s` | run `t`, then `s` on every goal that `t` produces |
| `repeat' t` | apply `t` to all goals, again and again, until it no longer applies |
| `all_goals t` | run `t` on every remaining goal |
| `·` | starts the proof of the next goal |
| `calc` | a chain of equalities, each step with its own proof; `_` stands for the previous right side |
| `congr 1` | to prove x + y = x' + y', prove x = x' and y = y'; the same for other operations |
| `ac_rfl` | proves an equation whose sides differ only in the order and bracketing of sums or products |
| `omega` | proves facts about addition, order and equality of integers and natural numbers |
| `grind` | an automatic prover: combines the known facts, by rules of algebra and order among others, to reach the goal. It does algebra only for types registered as one of its own rings ([the model](AxiomaticGeometry/Model/Setup.md) does this for the reals) |
| `push_cast` | rewrites "the rational of n + 1" as "the rational of n, plus 1", and the like |
| `exact_mod_cast p` | like `exact`, allowing for numbers moved between `Nat`, `Int` and `Rat` |
| `decide` | proves a statement by computing whether it is true |
| `abel` | (Mathlib) proves identities that hold in every commutative group, such as rearrangements of sums and differences |
| `ring` | (Mathlib) proves identities that hold in every commutative ring |

A general law such as x + 0 = x, used with `rw`, is applied to the first place it fits and to exact copies of that place. To use it somewhere else, it has to be named again, which is why a proof may list the same law twice or three times.
