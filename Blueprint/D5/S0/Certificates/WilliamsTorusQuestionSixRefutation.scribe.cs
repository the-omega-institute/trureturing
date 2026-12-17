using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates;

internal sealed class WilliamsTorusQuestionSixRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/williams2026twoquestions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A balanced coloring of the four-dimensional torus refutes Williams Question 6.",
        H("Williams Question 6 on two-step torus probabilities"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("williams-torus-question-six-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed symmetric convex hull"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Question 6 asks whether, in every dimension m ≥ 2, the attainable region is the convex hull of the pairs (t, t²) and (t², t) with t = 1 − r/(2m). "
                    + "The integer r ranges from 0 to 2m and must admit an independent exact r-cover of the nearest-neighbor grid ℤᵐ. Such a set is independent, and every vertex outside the set has exactly r neighbors in it. "
                    + "Gray and Johnson's criterion approximates the red and blue probabilities coordinatewise to every positive tolerance using a balanced coloring of an even-side torus. "
                    + "The torus has side n ≥ 4, and one coordinate changes by ±1 modulo n, the side length used by Williams's grid quotient. "
                    + "The walk starts uniformly within its color and has to remain in that color at both arrivals. Two-step returns count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("williams-torus-question-six-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A point outside the proposed hull in dimension four"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On side 60, color a vertex red when its first coordinate, represented in {0, …, 59}, is at least 40 or when x₁ + x₂ + x₃ + 2x₄ is 0 modulo 4. Color the other vertices blue. "
                    + "The first coordinate and residue give 240 equal-sized classes, 120 of each color. Counting ordered walks by their middle vertex gives sums of squared same-color degrees of 5032 and 3400 over the red and blue classes. "
                    + "The resulting pair is (629/960, 85/192). Reduction to side 60 preserves every signed coordinate step and the rates are exact on every positive multiple of 60.")),
                    Paragraph(Text(
                    "Write L(x,y) = y − 5x/4 + 3/8. The point gives L = −1/768. For t = 1 − r/8, the ordinary generator gives L(t,t²) = (r−2)(r−4)/64, and the swapped generator has L ≥ 1/8 for 0 ≤ r ≤ 8. "
                    + "Only r = 3 can make the ordinary value negative. Modulo 11, the commuting-shift identity forces period 11 along every axis of a putative cover indicator. "
                    + "Modulo 13, it propagates the exact equations at scales 1, 2, 4, 8 and 5 on the quotient. Their signed residues exhaust the nonzero residues modulo 11. "
                    + "The equations at a vertex outside the cover require 15 covered positions along the four coordinate lines, while independence at those scales allows at most one per line. "
                    + "The affine inequality therefore holds on the proposed hull, and the balanced torus point violates it."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("williams-2026-torus-question-6"),
                    ResolutionKind.Refuted)))));
}
