# Glück 2009: Is there a fourth Futamura projection?

STATUS: obtained.

**Citation.** Robert Glück. "Is There a Fourth Futamura Projection?" In *Proceedings of the 2009 ACM SIGPLAN Workshop on Partial Evaluation and Program Manipulation (PEPM'09)*, ACM, 2009, pp. 51-60. DOI 10.1145/1480945.1480954.
Fetched from https://gwern.net/doc/cs/algorithm/2009-gluck.pdf
On disk: `paperbin/gluck2009-is-there-a-fourth-futamura-projection.pdf` / `.txt` (two-column layout; grep phrases below are single-column fragments).

## What it says that matters

- Setting: purely extensional equations over specialisers `s` and compiler generators `cog = [[s]](s, s)`; no particular specialisation technique is assumed, so everything applies to supercompilers *if* one had a self-applicable one.
- **Theorem 1**: the class of self-generating compiler generators (those with `[[cog]] s = cog` for some `s`) equals the class of compiler generators produced by the third Futamura projection. So `[[cog]] s = cog` is a necessary *and* characterising check on a cogen obtained by double self-application. (Glück 2010 uses exactly this check: see `en-2010-gluck-self-applicable-online-partial-evaluator.md`.)
- A "fourth projection" exists as the equation `[[cog]] s' = cog'`: applying a cogen to a *different* specialiser yields a new cogen. The paper quotes an earlier source (its [16]) saying a fifth projection "is hardly imaginable since there is nothing left to specialize with respect to" (grep `of a fifth projection is hardly imaginable`), and argues that the fourth can nevertheless be applied to many specialisers.
- **Quasi self-application and the quasi-online cogen** (Section 4.3). Given an online specialiser `s_on` that is not self-applicable and an offline cogen `cog_off` (or offline specialiser `s_off`):
  - `gen_off,on = [[s_off]](s_on, p)`: a generating extension of `p` that produces the residual programs `s_on` would produce, but is itself built by the offline specialiser.
  - `cog_off,on = [[cog_off]] s_on`: one step turns the online specialiser into a compiler generator, "without self-application" of `s_on`.
  - This is the same move as Glück and Jørgensen 1994 (offline PE applied to an interpreter that embodies stronger propagation) and as Ruf and Weise's "strong online specialiser specialises a weak one", with the roles assigned by availability.
- **The status sentence**: the motivation for 4.3 is the flat statement that online specialisers constructed so far are not fully self-applicable. The citation attached to "online specializer" there is [17, 40, 47]; [40] is Sørensen-Glück-Jones "A positive supercompiler" and [47] is Turchin's "The concept of a supercompiler". So in 2009 Glück classifies the positive supercompiler and Turchin's supercompiler as not fully self-applicable, in a refereed paper, without qualification. (One year later he presents the Flowchart `onmix` as the exception.)
- What the quasi-online route requires: `s_on` must be written in the subject language of `s_off`, and `s_off` must specialise `s_on` well. The paper does not say how well an offline PE specialises an online specialiser with a history-based whistle; by the JGS argument the staticness tests and history comparisons are dynamic for `s_off` too, so the generating extension contains `s_on` largely unspecialised (it is then correct but no faster than running `s_on`). That last sentence is my inference, not the paper's.

## Verbatim quotes

Section 4.3 (in `paperbin/gluck2009-is-there-a-fourth-futamura-projection.txt`; grep `specializers constructed so far are not fully self-applicable`):
> "Suppose that we have an online specializer, s_on, and an offline compiler generator, cog_off, and that we wish to produce generating extensions that have the residual-program generation power of the online specializer (e.g., [17, 40, 47]). Unfortunately, the online specializers constructed so far are not fully self-applicable and, hence, no online compiler generator is available to produce the desired generating extensions."

Section 4.3 (grep `A solution to our generation problem is quasi self-application`):
> "A solution to our generation problem is quasi self-application [18], which applies an offline specializer to our online specializer"

Introduction (grep `write compiler generators directly instead`):
> "Based on this experience, the modern approach to the specialization of programs is to write compiler generators directly instead of writing self-applicable specializers"

Theorem 1 (grep `Theorem 1. The class of self-generating compiler generators is`):
> "Theorem 1. The class of self-generating compiler generators is [equal to the class of compiler generators produced by the third Futamura projection]" (bracketed completion from the abstract, which states the same equality: grep `between the class of self-generating compiler generators and the`)

## Notes for the design

- If the Lean supercompiler `scp` is ever doubly self-applied, the acceptance test is cheap and exact: `[[cog]] scp` must equal `cog` (textually, or up to renaming). It is necessary, not sufficient, for correctness.
- The hand-written-cogen route ("write the generating extension generator directly") is the route the PE community took instead of self-application. For supercompilation nobody in this line has written a "supercompiler cogen" by hand; the staged MRSC work (`en-2014-grechanik-klyuchnikov-romanenko-staged-mrsc.md`) stages the *search*, not the object program's static/dynamic split.
