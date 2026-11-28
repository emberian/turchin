# Turchin 1980: The language Refal, the theory of compilation and metasystem analysis

STATUS: obtained (scan, 261 PDF pages, usable text layer; preface and the compiler-compiler section read, the rest skimmed by grep)

## Citations

1. Valentin F. Turchin. "The Language Refal, the Theory of Compilation and Metasystem Analysis". Courant Computer
   Science Report #20, Courant Institute of Mathematical Sciences, New York University, February 1980. 245 pp.
   - Fetched from: http://pat.keldysh.ru/~roman/refal/1980-Turchin--The_Language_REFAL--The_Theory_of_Compilation_and_Metasystem_Analysis.pdf
   - On disk: `paperbin/turchin1980-language-refal-theory-of-compilation-metasystem-analysis.pdf` and `.txt`
2. Valentin F. Turchin. "The use of metasystem transition in theorem proving and program optimization". In:
   Automata, Languages and Programming (ICALP 1980), LNCS 85, Springer, 1980, pp. 645-657. (Venue and pages from memory, unverified.)
   - Fetched from: http://pat.keldysh.ru/~roman/refal/1980-Turchin--The_use_of_metasystem_transition_in_theorem_proving_and_program_optimization.pdf
   - On disk: `paperbin/turchin1980-use-of-metasystem-transition-theorem-proving-program-optimization.pdf` and `.txt` (not read beyond a grep)

Quotes join line breaks; scan artefacts in formulas are replaced by a description in square brackets.

## What it says that matters

- The report is the full pre-implementation design of the supercompiler project. The preface states the
  single-language requirement (metalanguage, ground language and implementation language of the
  supercompiler are all Refal) and that the economy of the whole scheme rests on self-application of the
  supercompiler `Cp`.
- Pages 233-236 derive the chain in the report's own notation ("partial metaintegral", "MST-formula"):
  compiled program `I1(e_p)`, compiled compiler `I2`, and compiler compiler (formula 12), with the remark
  that `I2` needs only the supercompiler applied to itself. The formulas themselves are damaged in the scan.
- It also contains ideas never implemented: walk grammars, metaderivatives/metaintegrals as operations
  on sets of computation paths. Klimov 2011 confirms these remained unimplemented.
- In 1980 the driving was still done by hand ("which is now performed manually", preface).

## Quotes

Preface, p. v-vi (grep: `whose essence is self-application of Cp`):

> "An important feature of our project is that the metalanguage M in which new languages are defined, the ground-level language L0, and the language in which the supercompiler is written, are all the same language, Refal. As shown in [1], this has the crucial advantage that only one supercompiler Cp from the metalanguage M into the language of an object machine M0 is needed for all languages Ln of all levels. To attain this surprising economy, we use a method, whose essence is self-application of Cp."

p. 235 (grep: `compiled compiler for the language L`):

> "Function I2 of no variables can be computed on the Refal machine. It is a compiled compiler for the language L. According to (7), we first use the target machine to translate e_p, then apply the result to input data e_d. Note that to produce this compiler we need only function T_m (the supercompiler), applying it, as one can see comparing (6) and (4), to itself."

p. 236 (grep: `as universal`):

> "Making the third metasystem transition, we receive the compiler compiler: [formula (12)] which is used according to the formula: [formula]. The compiler compiler (12) is as universal as the supercompiler Tm itself. It can be computed using the Refal machine only once."
