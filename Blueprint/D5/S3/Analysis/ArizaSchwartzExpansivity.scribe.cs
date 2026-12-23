using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class ArizaSchwartzExpansivityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/ArizaSchwartzExpansivity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/ariza2026schwartzexpansivity");
    private static readonly LibraryNoteRef InverseTrajectories =
        LibraryNoteRef.Create("D5/L/Analysis/henriquezamadorrojas2026schwartzdynamics");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The norm of index one already detects positive topological expansivity.",
        H("Positive expansivity of odd polynomial composition on Schwartz space"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ariza-polynomial-comp-clm"),
                DeclarationHandle.Create(Module + ".polynomialCompCLM"),
                H("The polynomial composition operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a real polynomial P of degree greater than one, evaluation has temperate growth. " +
                    "The ratio of |P(x)| to |x| tends to infinity at both ends, giving a uniform bound " +
                    "|x| ≤ C(1 + |P(x)|). Mathlib's SchwartzMap.compCLM gives the continuous linear map " +
                    "sending f to f composed with P."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ariza-weighted-schwartz-norm"),
                DeclarationHandle.Create(Module + ".arizaNorm"),
                H("Ariza's weighted Schwartz norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Equation (2.1) takes the maximum, over derivative orders j from zero through m, " +
                    "of the supremum over real x of (1 + |x|) to the power m times the norm of the jth derivative. " +
                    "The standard Schwartz seminorms bound each weighted expression."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ariza-odd-polynomial-positive-expansivity"),
                DeclarationHandle.Create(Module + ".oddPolynomial_positiveExpansivity"),
                H("Ariza's question on odd polynomials"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, InverseTrajectories),
                Blocks(
                    Paragraph(Text(
                        "For every real polynomial of odd degree at least three, each nonzero Schwartz function " +
                        "has an unbounded positive orbit under composition in the norm of index one. For every " +
                        "real threshold, some iterate and some real point already exceed it in unweighted " +
                        "first derivative norm. The theorem applies to real and complex scalars and normed targets.")),
                    Paragraph(Text(
                        "The square Q of P under composition has odd degree and a positive leading coefficient. " +
                        "Its two tails give surjectivity, and each fibre is finite. The greatest preimage r(y) " +
                        "increases strictly with y by the intermediate value theorem on the right tail of Q. " +
                        "Since |Q(x)| exceeds |x| for large |x|, every backward orbit obtained by iterating r " +
                        "stays bounded. The orbit is monotone, with either direction allowed, and continuity " +
                        "of Q makes its limit a fixed point.")),
                    Paragraph(Text(
                        "A uniform derivative bound would bound the difference between the function at y and at " +
                        "the fixed-point limit by a constant times the distance from the backward iterate to its " +
                        "limit. Every value of the function would then occur at one of the finitely many roots of " +
                        "Q−X. Continuity forces a constant function, and Schwartz decay forces that constant to be zero. " +
                        "The even iterates of P suffice, since they are precisely the iterates of Q.")),
                    Paragraph(Text(
                        "Henriquez-Amador and Rojas use a monotone inverse trajectory for invertible symbols " +
                        "under their derivative hypothesis in Theorem 7(1). The greatest-preimage construction " +
                        "handles polynomial symbols with multiple preimages."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ariza-2026-odd-polynomial-schwartz-expansivity"), ResolutionKind.Proved)))));
}
