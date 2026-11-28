# Turchin, Nemytykh 1994: "To Friends" (e-mail announcing the first self-application)

STATUS: obtained (4-page PDF of the e-mail)

## Citation

Valentin Turchin, Andrei Nemytykh. "To Friends" (Friends.to). Electronic mail, The City College of the
City University of New York, 04.04.1994. 4 pp.

- Fetched from: http://refal.botik.ru/library/Valetin-F-Turchin_Friends-To_04-04-1994.pdf
- On disk: `paperbin/turchin-nemytykh1994-friends-to-letter-self-application.pdf` and `.txt`
- Quotes join line breaks; nothing else changed.

## What it says that matters

- This is the primary dated record of the first automatic self-application: 4 April 1994, SCP3 at CCNY.
- It gives the only timings: the three tests that later became Tests 2, 3, 4 of the LNCS 1110 paper took
  1 s, 3 s and 23 s. The machine is not named in the letter (the companion 1995 report ran on a PC/486).
- It names two enabling changes (metasystem jumps; elevation of free variables) and one helper
  (restriction to flat Refal). It says elevation is "of vital importance for self-application".
- Sizes: 302 sentences of extended Refal, 347 of strict Refal after manual translation, 499 flat.
- The object program at level 0 is `Fab` in all three tests.

## Quotes

p. 1 (grep: `We report the creation`):

> "We report the creation of a self-applicable supercompiler. It is still in the state of debugging, but we have run successfully a few very simple tests -- mostly with the "classical" function Fab"

p. 1 (grep: `completely automatic fashion`):

> "Here are three tests with this function. All tests were run in a completely automatic fashion; no adjustments have been done."

Test 1, p. 1-2 (grep: `Computation time: 1 sec`):

> "This is a correctness check. All work is done by Scp1, with Scp2 as a simple supervisor. Computation time: 1 sec."

Test 2, p. 2 (grep: `Computation time was 3 sec`):

> "Here the argument of Fab is s2 e1, and we raise s2 to become a free variable in the call of Scp1. Computation time was 3 sec."

Test 3, p. 3 (grep: `Computation time 23 sec`):

> "Here we raise the whole argument e1. Computation time 23 sec."

p. 3 (grep: `too early to speak`):

> "It is too early to speak of real practical applications of self-applicable supercompilation. Debugging and improvements are in order. But a self-applicable supercompiler does, finally, exist."

p. 3-4 (grep: `of vital importance for self-application`):

> "There are two major advancements in the present Scp as compared to the earlier models. The first: MS jumps from one level to another, which allow to avoid interpretation when a direct computation is possible. Second: the concept of the ELEVATION of a free variable is introduced -- it is of vital importance for self-application. Also, the restriction of the input language to flat Refal helped a lot."

p. 4 (grep: `its volume: 302 sentences`):

> "The supercompiler itself, i.e. Scp2, is for flat Refal programs. It is written in the extended Refal; its volume: 302 sentences. It was manually translated into strict Refal; the volume became 347 sentences. Then it was automatically translated into a flat form (499 sentences), which then was used as Scp1."
