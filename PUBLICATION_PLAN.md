# Publication plan for Neural Network Verification

**We aim to publish the first edition (v1.0) by June 30, 2027.**

By the end of the book, readers should be able to build a small neural network verifier, run it on an ACAS Xu property, and explain how to check a verification result.
We'll use that goal to decide what belongs in the first edition.
The proposed subtitle is *From First Principles to Building a Modern Verifier*.

The [December 20, 2026 draft](https://github.com/dynaroars/nnv/blob/6a32281bc1d81f7c6e40c3cc397c39d2f9319952/docs/book.pdf) has 179 pages, 12 main chapters, four background chapters, and four programming assignments.
The PDF contains 23 `[sorry]` markers, including four in the preface.
Each marks a passage that needs an author's review.
We'll also check the unmarked claims, examples, and exercises.

## Schedule for 2027

| When | Work | What should be ready |
| :-- | :-- | :-- |
| January | Agree on the scope, divide the review among ThanhVu Nguyen, Hai Duong, and Thanh Le, and invite instructors to try a lecture. | A list of open issues by chapter, each with an author and a second reader. |
| February | Complete missing explanations and correct the technical material. | A draft for reviewers and a lecture that an instructor can teach independently. |
| March | Run all examples and test the assignments in a clean environment. | Tested code, dependency versions, expected results, and a list of reproducible problems. |
| April | Collect external reviews and classroom feedback. | A prioritized list of corrections and decisions on what to defer. |
| May | Incorporate corrections, repeat the tests, and check the final PDF. | A release candidate, citation, and instructor materials. |
| June | Have all three authors review the release candidate. | A dated, citable first edition if the checks below pass, or a clearly labeled preview. |
| Fall | Offer tutorials and invite instructors to adopt a chapter, assignment, or course. | A record of independent use and an errata page for the next revision. |

## First-edition checklist

### Technical review

- [ ] Review every marked passage in [book.tex](book.tex) and resolve the underlying question before removing the marker.
- [ ] Check definitions, theorem statements, assumptions, and derivations, including the NP-completeness argument in Chapter 3.
- [ ] Recompute the worked examples by hand and compare them with the code, e.g., check the bounds in the abstraction examples.
- [ ] In Chapter 8, walk through a complete verification proof and explain what the checker establishes and which assumptions it relies on.
- [ ] Compare Chapter 10 with a specific [NeuralSAT](https://github.com/dynaroars/neuralsat) release and document any deliberate simplifications.
- [ ] Ask three to five external researchers to review selected chapters.
  Give each reviewer specific questions and record how we addressed the feedback.

### Code and assignments

We'll run every executable example from a clean checkout.
Document the commands, versions, inputs, and expected outputs so another person can reproduce the results.
Have someone other than the author complete each assignment from the [student templates](pa/templates).
Keep intentional student exercises separate from unfinished manuscript work.

| Assignment | What to test |
| :-- | :-- |
| [PA1](pa/pa1.tex) | Encode a small network with symbolic execution and Z3 and compare the result with a hand calculation. |
| [PA2](pa/pa2.tex) | Compute interval and zonotope bounds and compare them with the exact result from PA1. |
| [PA3](pa/pa3.tex) | Use the PA2 abstraction in branch and bound and trace how splitting and pruning affect the search. |
| [PA4](pa/pa4.tex) | Load an ACAS Xu network and a property, run the verifier, and check the reported outcome. |

### Classroom test

In the first week of January, we'll send a one-page outline to three to five instructors outside GMU and ask for a March or April class slot.
Aim for three trials, with at least one instructor teaching the material independently.
If spring courses are full, ask a colleague to lead a reading group.

We'll use one small ReLU network throughout a 75-minute lecture titled *How do we know a neural network verifier got it right?*

| Minutes | Activity |
| :-- | :-- |
| 0–15 | State the property and describe what a counterexample would look like. |
| 15–35 | Split the input range into cases and check the property by hand. |
| 35–55 | Run NeuralSAT in a notebook and compare its answer with the hand calculation. |
| 55–75 | Inspect a proof for the same problem, run [APTPchecker](https://github.com/dynaroars/aptpchecker), and discuss what the result means. |

- [ ] Publish the chapter, slides, notebook, tested proof file, exercise, and instructor notes at one stable URL.
- [ ] Ask an outside reader to run the notebook without help.
- [ ] Ask instructors where students got stuck, what took too long, and whether they would use the material again.
- [ ] Revise the relevant chapters and lecture together.

## Publication and distribution

- [ ] Finalize the title, cover, author credits, contents, bibliography, index, and suggested citation.
- [ ] Build the PDF from a clean checkout and check links, citations, cross-references, figures, and code listings.
  Ensure the [repository PDF](docs/book.pdf) matches the edition we intend to publish.
- [ ] Keep the [free PDF](https://roars.dev/nnv/book.pdf) available and identify its edition and date on the cover.
  Make the book's README point to the PDF, lecture, assignments, citation, and errata.
- [ ] Tag the reviewed source as `v1.0` and archive that exact edition with a persistent identifier, e.g., a DOI.
  Link the archived edition and the current draft separately.
- [ ] Explore a print edition with MIT Press, Cambridge University Press, Springer, or Now Publishers.
  Ask about review, production, and whether all authors can keep a free, updatable edition online before committing to a publisher.
- [ ] Offer a tutorial based on the tested lecture, e.g., at CAV or NeurIPS, and share it with departments and summer schools.
  Track which instructors use the materials independently and which assignments they reuse.

### June decision

We'll release v1.0 when we have resolved the technical review, verified the examples and assignments, addressed external feedback, and approved the final PDF.
If any of that work remains, we'll publish a dated preview with a list of open issues and release the tested lecture separately.
We can release the free edition while we explore print publication.

## Later editions

Defer a full searchable HTML edition, interactive visualizations, broader coverage of transformers and LLMs, additional verification frameworks, and extensive Lean formalizations.
We'll ask readers and instructors which additions would help them most.
