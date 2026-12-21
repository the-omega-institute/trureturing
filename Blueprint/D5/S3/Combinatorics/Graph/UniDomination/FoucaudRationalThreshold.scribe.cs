using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination;

internal sealed class FoucaudRationalThresholdDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Foucaud =
        LibraryNoteRef.Create("D5/L/Combinatorics/foucaudetal2026unidomination");
    private static readonly LibraryNoteRef Ducker =
        LibraryNoteRef.Create("D5/L/Combinatorics/dockeretal2026exactcover");
    private static readonly LibraryNoteRef Polarity =
        LibraryNoteRef.Create("D5/L/Combinatorics/goddardetal2000redundance");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "NP-completeness for fixed rational weak uni-domination thresholds on finite simple graphs.",
        H("Rational intermediate thresholds for non-overlapping uni-domination"),
        Blocks(Describe.Lean(
            DescribeId.Create("foucaud-rational-intermediate-threshold"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/FoucaudRationalThreshold.registered_45946"),
            H("The weak threshold language is NP-complete"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Foucaud, Ducker, Polarity),
            Blocks(
                Paragraph(Text("The quotient is taken in the rationals, then interpreted as a real number in the threshold. Every rational strictly between one and four has a natural numerator and positive natural denominator. A fixed pair selects a language whose inputs are binary words.")),
                Paragraph(Text("A graph on vertices indexed from zero through its order minus one is encoded by one bit equal to one per vertex, a separator zero, and the full row-major adjacency matrix. Valid words have exactly the prescribed payload length, a symmetric matrix and a zero diagonal. The order-zero graph has the one-bit encoding zero. The language rejects malformed words.")),
                Paragraph(Text("On a valid word for a graph of order "), Math(F.Id("n")),
                    Text(", membership is "), Math(WeakComparison()), Text(". Here "),
                    Math(F.Id("F")), Text(" maximizes the sum of the sizes of pairwise disjoint closed neighborhoods of selected vertices. Each covered vertex contributes once.")),
                Paragraph(Text("Foucaud, Gerard, Laforest and Pham give the split-graph reduction at four in Theorem 9 and Appendix B. The binary reduction uses a regular exact cover instance with three ones per row and column and distinct rows. A polarity graph adds a known packing value. The least number of isolated vertices that crosses the weak cutoff makes the new ceiling equal to the old ceiling plus the added packing value.")),
                Paragraph(Text("The verifier uses one certificate bit per vertex. It checks disjointness of the selected closed neighborhoods and compares the squared integer threshold with the squared certified weight after clearing the positive denominator. The reduction and verifier admit polynomial bounds in the length of the explicit input, for each fixed pair."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("foucaud-2026-rational-intermediate-uni-domination-thresholds"),
                ResolutionKind.Proved)))));

    private static Formula Statement() => F.Disp(F.Seq(
        F.Forall, F.Sp, F.Id("a"), F.Comma, F.Sp, F.Id("d"), F.Sp, F.InMacro, F.Sp,
        F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Quad,
        F.D(0), F.Sp, F.Lt, F.Sp, F.Id("d"), F.Sp, F.Land, F.Sp,
        F.D(1), F.Sp, F.Lt, F.Sp, Quotient(), F.Sp, F.Lt, F.Sp, F.D(4),
        F.Sp, F.Implies, F.Sp, F.Operatorname, F.Grp(F.Id("NPComplete")),
        F.Open, F.Id("L"), F.Underscore, F.Grp(F.Id("a"), F.Comma, F.Id("d")), F.Close));

    private static Formula WeakComparison() => F.In(F.Seq(
        Quotient(), F.Sp, F.Sqrt, F.Grp(F.Id("n")), F.Sp, F.Le, F.Sp,
        F.Id("F"), F.Open, F.Id("G"), F.Close));

    private static Formula Quotient() => F.Seq(F.Frac, F.Grp(F.Id("a")), F.Grp(F.Id("d")));
}
