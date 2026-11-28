# Romanenko 1987/1988: A compiler generator produced by a self-applicable specializer ...

STATUS: obtained (English paper, clean text; Russian preprint, scan re-OCRed)

## Citations

1. Sergei A. Romanenko. "A Compiler Generator Produced by a Self-Applicable Specializer Can Have a Surprisingly
   Natural and Understandable Structure". In: D. Bjørner, A. P. Ershov, N. D. Jones (eds.), Partial Evaluation
   and Mixed Computation, North-Holland, 1988, pp. 445-463.
   - Fetched from: http://pat.keldysh.ru/~roman/publications/1988-Romanenko--A_Compiler_Generator_Produced_by_a_Self-Applicable_Specializer.pdf
   - On disk: `paperbin/romanenko1988-compiler-generator-produced-by-self-applicable-specializer.pdf` and `.txt`
2. С. А. Романенко. «Генератор компиляторов, порождённый самоприменением специализатора, может иметь ясную и
   естественную структуру». Препринт ИПМ им. М. В. Келдыша АН СССР № 26, Москва, 1987. 39 с.
   - Fetched from: http://pat.keldysh.ru/~roman/publications/1987-Romanenko--Generator_kompilyatorov__porozhdennyj_samoprimeneniem_specializatora--ru.pdf
   - On disk: `paperbin/romanenko1987-generator-kompilyatorov-porozhdennyj-samoprimeneniem-spetsializatora.pdf`, `.ocr.txt`
3. Related, same author: «Мета-мета-вычисления и специализация программ» (1988), on disk as
   `paperbin/romanenko1988-meta-meta-vychisleniya-i-spetsializatsiya-programm.pdf`, `.ocr.txt`.

Quotes join line breaks.

## What it says that matters

- This is the first Soviet self-applicable specialiser from the Refal group ("the Moscow specializer",
  later Unmix). It is an **off-line partial evaluator**, not a supercompiler, built in 1986 after Jones sent
  the description of the Copenhagen mix.
- Object language is **not Refal** but RL ("Refal-Lisp"): Refal's data (expressions with concatenation and
  parentheses) with Lisp-like control: fixed-arity first-order functions, `if`, `call`, selectors
  `first/last/bf/bl/cont`, constructors `br/expr`, predicates `symbol/equal`. Refal programs are compiled to RL
  first. Stated reason: pattern matching complicates a Copenhagen-style specialiser.
- Structure: `Spec = Raise-Ar ∘ Reduce-Ar`. The arity reducer is: K/U abstract interpretation (binding-time
  analysis) classifying both parameters and functions, annotation that splits the program into a K-program
  and a U-program, then the meta-interpreter `M-Int`. Residual calls (`callr`) are annotated by hand, as in
  Copenhagen mix. The arity raiser is an automatic post-pass (type analysis, parameter splitting, local
  optimisation); it replaces mix's hand-written variable-splitting annotations.
- What was self-applied: not `Spec(Spec, Int)` literally but `Spec(M-Int, Ann-Int)`, and for the compiler
  generator `Spec(M-Int, Ann-M-Int)`: only the meta-interpreter is specialised, with respect to an
  already-annotated program. Compilers were obtained from four interpreters (two-register machine, finite
  automata, RL itself, strict Refal).
- Key design point for self-application: K-values are kept as plain object expressions and U-values as RL
  terms. In mix a known value is itself coded as `(quote C)`, so every access to static data in the
  generated compiler pays a decode. Different representations remove that layer. This is the same
  metacode-overhead problem that Turchin attacks with metasystem jumps, solved statically.
- No sizes or timings are given. The reported result is qualitative: the generated compiler generator was
  readable after hand-renaming of functions (`Spec-Term-1` ... `Spec-Term-45`), and its rules for turning
  interpreting functions into compiling ones could be written down (sec. 9).

## Quotes (English paper)

p. 446 (grep: `seems to be the main difficulty that impedes`):

> "Classifying all function calls as residual or eliminable proved to be a hard problem for the computer. This problem seems to be the main difficulty that impedes the self-application of completely automatic non-trivial specializers [Tur 86]."

p. 447 (grep: `the ugliness of the compiler`):

> "Whereas the compilers were still within the human comprehension, the ugliness of the compiler generator prevented any attempt at reading it."

p. 448 (grep: `tends to`, next line `complicate the operation of the specializer`):

> "Refal provides high-level facilities (such as pattern matching), which enables symbolic manipulation algorithms to be written in the form that is clear and simple from the human point of view. However, as far as a specializer like the Copenhagen one is concerned, these facilities tends to complicate the operation of the specializer. This induced the author to choose an alternative approach."

pp. 447-448 (grep: `principle of self-`):

> "Thus, instead of being placed under the command of a supervisory device (as, for example, has been done in [Tur 80, 86]), the meta-interpreter is made to follow the directions inserted into the annotated program. This is the second principle the Copenhagen specializer is based upon. This principle might be referred to as "the principle of self-surveillence"."

p. 458 (grep: `by evaluating Spec(M-Int,Ann-Int) instead of Spec(Spec,Int)`):

> "It is a peculiarity of both the Moscow specializer and the Copenhagen one that interpreters can be converted to compilers by evaluating Spec(M-Int,Ann-Int) instead of Spec(Spec,Int), where M-Int is the meta-interpreter, Int is an interpreter, and Ann-Int is the result of annotating Int. Similarly, a compiler generator can be produced by evaluating Spec(M-Int,Ann-M-Int)"

p. 458 (grep: `interpreter of the strict Refal`):

> "Among the interpreters converted are a simple interpreter implementing an imperative two-register machine (which is essentially the same as the interpreter described in [JSS 85b]), an interpreter of finite automata, the RL-interpreter presented above, and an interpreter of the strict Refal [Tur 86]."

p. 459 (grep: `Term-45`):

> "As could be expected, the names of functions appearing in the compiler generator proved to be, in many cases, rather insipid (for instance, the names Spec-Term-1, Spec-Term-2, ..., Spec-Term-45). Nevertheless, these names having been replaced by the author's hand with more suggestive ones, the compiler generator turned out to be quite readable."

p. 461 (grep: `disastrous`):

> "As far as the Copenhagen specializer is concerned, K- and U-values are treated in a different way: any value assigned to a K-parameter, instead of being an ordinary constant, is a representation of the constant in the form of a term of the semantic metalanguage. In other words, instead of a constant "C", use is made of the term "(quote C)". This has a disastrous effect on the size and readability of the compilers generated."

## Quote (Russian preprint, title page and abstract; file `...spetsializatora.ocr.txt`, grep: `самоприменимого спец`)

> «Оп[и]сана структура и принципы работы самоприменимого спец[иа]лизатора программ, а также принципы работы генератора компиляторов, автоматически порожденного самоприменением спец[иа]лизатора. Показано, что структура порождаемых компиляторов улучшается, если использовать различное представление для значений К- и [U]- переменных, разде[л]ение программы на К- и [U]-функции, а также автоматическое повышение арности функций.»

[Describes the structure and principles of a self-applicable program specialiser, and of the compiler
generator produced automatically by self-application of the specialiser. Shows that the structure of the
generated compilers improves if one uses different representations for the values of K- and U-variables,
splits the program into K- and U-functions, and raises function arities automatically.]
