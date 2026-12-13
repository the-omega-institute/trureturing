using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.LatticePaths;

internal sealed class CourtielConjecture21RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/LatticePaths/CourtielConjecture21Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/courtielmelczermishnaraschel2017weightedwalks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficientwise converse for weighted lattice walks in the nonnegative orthant.",
        H("Courtiel–Melczer–Mishna–Raschel’s Conjecture 21"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("courtiel-conjecture-21-coefficient"),
                DeclarationHandle.Create(Prefix + "coefficient"),
                H("The origin-walk coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For a finite set of integer steps, each length-n word is indexed by a function from Fin n to the step set. "
                    + "The coefficient at a nonnegative endpoint exponent and time degree n sums the products of the step weights "
                    + "over those words whose vertices all lie in the orthant and whose endpoint has that exponent. "
                    + "This implements equations (34) and (35), with unit step weights for the unweighted series."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("courtiel-conjecture-21-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The published implication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Conjecture 21 in section 5.6.1 quantifies over finite step sets in arbitrary dimension and strictly positive "
                        + "step weights. For real scaling constants α₁, …, α_d and β satisfying equation (36), "
                        + "it asserts both centrality and the exponential formula on every step with those same constants.")),
                    Paragraph(Text(
                        "Equation (36) is imposed for every nonnegative endpoint exponent and every natural time degree, "
                        + "including degree zero and endpoints unreachable from the origin. The unweighted coefficient is "
                        + "multiplied by the product of the coordinate scales raised to the endpoint exponents and by β raised "
                        + "to the time degree. Definition 12 compares legal words of equal length with a common arbitrary start "
                        + "and equal endpoints. The step formula assigns weight β times the product of the coordinate scales "
                        + "raised to the signed integer coordinates of each step."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("courtiel-conjecture-21-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Refutation by two interior loops"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take e = (1,0,0), a = (0,−1,2), b = (0,2,−1), and c = (0,−1,−1). The steps are e, −e, a, b, c. "
                        + "The weight of a is two and each other weight is one.")),
                    Paragraph(Text(
                        "From the nonnegative x-axis each of a, b and c produces a negative coordinate. "
                        + "Induction on a legal word from the origin keeps every vertex on the axis and gives total weight one. "
                        + "Termwise equality of the finite sums at each index gives the series identity with all scales one.")),
                    Paragraph(Text(
                        "From (1,2,2), the words abcabc and eee(−e)(−e)(−e) are legal length-six loops. "
                        + "The first has weight four and the second has weight one, so the centrality conjunct fails. "
                        + "The all-step formula with the exhibited unit scales would also assign weight one to a."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("courtiel-2017-conjecture-21-weighted-lattice-walks"),
                    ResolutionKind.Refuted)))));
}
