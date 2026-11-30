using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Walks.Q61Clock;

internal sealed class Q61PrimitiveValueLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Walks/Q61Clock/Q61PrimitiveValueLimit";
    private const string Digest =
        "Attained finite-horizon offline maxima and normalized value limits under one-edge connectivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Subadditive"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Set.Finite.List")),
        H("Physical finite-horizon values and their limits"),
        Blocks(
            Paragraph(Text("Question 6.1 in Tom Meyerovitch and Aidan Young's Rationality and "
                + "computability of the covering radius for sofic shifts (arXiv:2603.21449v1) concerns "
                + "exact computation and field membership of the offline value for primitive graphs. "
                + "The limit argument here supplies an ingredient for the marked compiler family, "
                + "whose Alice graph has a one-edge connector between every ordered pair of vertices. "
                + "The decision problem and field membership question require additional arguments. "
                + "https://arxiv.org/html/2603.21449v1#S4.E6 "
                + "https://arxiv.org/html/2603.21449v1#S6.Thmlemma1")),
            Describe.Lean(
                DescribeId.Create("physical-horizon-payoffs"),
                DeclarationHandle.Create(Module + ".horizonPayoffs"),
                H("Free-start physical payoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an Alice edge graph G, real matrices A on a finite nonempty "
                    + "Bob state set W, and a natural horizon n, take every legal Alice walk of length n "
                    + "with both Alice endpoints free. Its payoff is matrixMinimum A of its edge list, "
                    + "the minimum accumulated weight over Bob walks in the complete graph on W with "
                    + "both Bob endpoints free. The set consists of these real payoffs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("attained-horizon-maxima"),
                DeclarationHandle.Create(Module + ".exists_best_horizons"),
                H("Every free-start horizon has a greatest payoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Suppose Alice's vertex type is nonempty, its edge type finite, and "
                    + "every ordered pair of Alice vertices has a walk of length one. There exists a "
                    + "sequence best of real numbers such that for every natural n, best(n) is a greatest "
                    + "element of horizonPayoffs G A n. The self-connector supplies walks at all horizons, "
                    + "including the empty walk at zero. Finiteness of the length-n edge lists supplies "
                    + "attainment even when several walks have an identical payoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bounded-defect-value-limit"),
                DeclarationHandle.Create(Module + ".exists_value_with_upper_bound"),
                H("A bounded connector defect gives a value limit and finite upper control"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Under the free-start hypotheses, let C be nonnegative and assume "
                        + "every matrix entry A(e,i,j) has absolute value at most C. There exist a real "
                        + "value v and a sequence best such that best(n) is an attained greatest physical "
                        + "payoff at every natural horizon, best(n)/n tends to v as n tends to infinity, "
                        + "and best(n) ≤ C + (n+1)v for every natural n.")),
                    Paragraph(Text("The endpoint score recurrence bounds a length-n payoff between "
                        + "−nC and nC. Concatenate two maximizing legal walks using a single connecting "
                        + "edge. Free-endpoint min-plus payoff is superadditive under word concatenation "
                        + "and that connector costs at least −C, giving best(n)+best(m)−C ≤ best(n+m+1). "
                        + "The shifted sequence u(0)=0, u(n+1)=C−best(n) is subadditive and its normalized "
                        + "terms are bounded below. The subadditive limit theorem gives convergence and "
                        + "the bound through its infimum characterization."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-value-limit"),
                DeclarationHandle.Create(Module + ".exists_isValueLimit"),
                H("A finite real matrix family has a physical value limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With nonempty Alice vertices, finitely many Alice edges, a one-edge "
                    + "connector between every ordered vertex pair, and finite nonempty Bob states, "
                    + "every real matrix family A admits a real value v satisfying IsValueLimit G A v. "
                    + "A finite uniform absolute entry bound exists by taking the supremum of zero "
                    + "together with all absolute entries."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-start-physical-payoffs"),
                DeclarationHandle.Create(Module + ".fixedStartHorizonPayoffs"),
                H("Physical payoffs with a prescribed Alice start"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each natural n and prescribed Alice vertex s, take the "
                    + "matrixMinimum over the edge list of every legal length-n Alice walk starting at s "
                    + "and ending at any Alice vertex. Bob's two endpoints are free as before."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fixed-start-value-limit"),
                DeclarationHandle.Create(Module + ".fixed_start_value"),
                H("Every prescribed Alice start has the same normalized value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume finitely many Alice edges, one-edge connectivity, and a real v "
                        + "satisfying IsValueLimit G A v. For each Alice start s there exists a sequence "
                        + "of attained greatest elements of fixedStartHorizonPayoffs G A s n, for every "
                        + "natural n, whose values divided by n tend to v.")),
                    Paragraph(Text("A fixed-start maximum is at most the corresponding free-start maximum. "
                        + "A single edge from s to the initial vertex of any free-start maximizing walk "
                        + "prepends a bounded cost and increases its horizon by one. Finiteness supplies "
                        + "a common lower bound on the single-edge payoffs and attainment of every "
                        + "fixed-start maximum. Dividing the upper and lower estimates by the horizon "
                        + "and taking limits gives the same v."))),
                DescribeRole.Theorem))));
}
