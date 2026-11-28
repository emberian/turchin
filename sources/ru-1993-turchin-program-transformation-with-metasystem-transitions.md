# Turchin 1993: Program transformation with metasystem transitions

STATUS: obtained (introduction and conclusions read; the worked derivations skimmed)

## Citation

Valentin F. Turchin. "Program transformation with metasystem transitions". Journal of Functional Programming
3(3), July 1993, pp. 283-313.

- Fetched from: Cambridge University Press (cambridge.org, article id F0D67B654FB2C053A961551C357B92E9, PDF served openly)
- On disk: `paperbin/turchin1993-program-transformation-with-metasystem-transitions.pdf` and `.txt`
- Quotes join line breaks.

## What it says that matters

- The paper is not about self-application of the supercompiler. It proposes a different use of an extra
  level: instead of `Scp(F)` do `Scp(Int(F))`, where `Int` is an interpreter that does something the
  supercompiler does not (here: keeps and manipulates computation histories, regular-expression-like "walk
  grammars"). The supercompiler removes the interpretation layer and the residual program inherits the
  effect of `Int`'s cleverness. Examples: merging iterative loops, function inversion.
- All derivations were done **by hand**; no supercompiler capable of them existed in 1993.
- Its closing question is whether adding a further level `Scp > Int2 > Int1 > F` keeps paying, and it
  gives the argument against: the gain came from `Int` being clever, and applying the same `Int` to itself
  adds no new cleverness. This is Turchin's own statement that a tower of identical levels need not gain power.
- Klimov 2011 records that these walk-grammar methods "were not brought to concrete algorithms and strategies".

## Quotes

Abstract, p. 283 (grep: `Although done by hand`):

> "It is an instance of applying the principle of metasystem transition to program transformation. The potential of the method is shown by giving examples including function inversion and merging iterative loops. Although done by hand, the derivations of the present paper can be automated."

Sec. 9, pp. 310-311 (grep: `applying the same Int to itself will not really enhance the method`):

> "There is an intriguing question here: how much can the power of the method be enhanced by consecutive multiple-level metasystem transitions [...] On one hand, when we did this transition for the first time, i.e. from F to Int1, the power of the method increased greatly. Thus treating Int1 as F before and adding Int2 we may hope to obtain even better results. On the other hand, our success has been due to the fact that we used a 'clever' version of Int. Then we could reason that applying the same Int to itself will not really enhance the method. So, the question is open for further research."

Sec. 9 (grep: `without developing any new programs`):

> "It still may be possible that the steps towards greater power of program transformers could be made by just writing out the next formula of metasystem transition, without developing any new programs. If this does not work that simply, it should be possible to make improvements on each metasystem level."

Klimov 2011 on this paper (`paperbin/klimov2011-o-rabotax-turchina-sorucom.txt`, grep: `они не были доведены до конкретных алгоритмов`):

> «Сузив класс грамматик (по сравнению с отчетом-80 [11]) до регулярных выражений, он вчерне разработал методы, описанные в статье 1993 года [22]. Однако, они не были доведены до конкретных алгоритмов и стратегий и еще ждут продолжения.»

[Having narrowed the class of grammars (compared with the 1980 report) to regular expressions, he worked out in
draft the methods described in the 1993 paper. However, they were not brought to concrete algorithms and
strategies and still await continuation.]
