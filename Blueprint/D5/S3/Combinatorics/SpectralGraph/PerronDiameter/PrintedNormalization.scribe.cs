using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.PerronDiameter;

internal sealed class PrintedNormalizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/PerronDiameter/PrintedNormalization.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/dudarov2023image");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paths of growing diameter refute the printed distance Perron bound with denominator n.",
        H("Refutation of the printed Perron coordinate mean bound"),
        Blocks(
            Entry("IsUnitPerron", "perron-unit-vector", "Nonnegative unit Perron eigenvector",
                "CographDistanceCotree.distanceMatrix takes any simple graph on its original vertex "
                + "type and casts each native graph distance to a real entry. For connected graphs "
                + "these are shortest-path edge counts. The vector has nonnegative entries and unit "
                + "squared norm. It solves the real matrix eigenvector equation with a nonnegative "
                + "real eigenvalue equal to the spectral radius of the complexified distance matrix.",
                AssessedProvenance.FromRepo(Source)),
            Entry("claim", "perron-printed-claim", "The printed diameter bound",
                "The unnumbered problem in §2.3, p. 6 of arXiv:2307.04740v1, divides the coordinate "
                + "sum S by the order n. A single real-valued function f of natural diameters must tend "
                + "to zero and satisfy S/n ≥ (1 + f(d))/√2 for every finite connected simple graph "
                + "of positive diameter d and every nonnegative unit distance Perron vector. "
                + "The claim allows either sign for f.",
                AssessedProvenance.FromLiterature(Source)),
            Describe.Lean(
                DescribeId.Create("perron-printed-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Paths refute the printed diameter bound"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Operatorname, Grp(F.Id("claim")))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The path on d + 1 vertices has diameter d. Its distance matrix has strictly "
                        + "positive off-diagonal entries, so Perron–Frobenius gives a positive eigenvector "
                        + "at the spectral radius. Scale it to unit Euclidean norm. Cauchy–Schwarz gives "
                        + "S/n ≤ 1/√n, which tends to zero along these paths. The proposed lower bound "
                        + "tends to 1/√2 for any f tending to zero.")),
                    Paragraph(Text(
                        "For the path on m + 2 vertices, GraphDistance.pathGraph_dist gives the "
                        + "distance m + 1 between the endpoints, so the diameter is at least m + 1. "
                        + "Choose the path large enough that f(d) > −1/2 and n ≥ 16. Then "
                        + "S/n ≤ 1/4 and (1 + f(d))/√2 > 1/4."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("dudarov-et-al-2023-perron-diameter-normalization"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Entry(string name, string id, string title, string prose,
        AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
