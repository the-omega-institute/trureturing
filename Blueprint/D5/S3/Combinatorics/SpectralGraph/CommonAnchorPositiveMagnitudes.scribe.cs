using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CommonAnchorPositiveMagnitudesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/michelodonnchabasu2026spectralangles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive magnitudes on an affine equation",
        H("Positive magnitudes on an affine equation"),
        Blocks(
            Node("exists_positive_iff", "The positive equation and strict cap", DescribeRole.Theorem,
                "For every finite index type, real coefficient families a and b, and real s and c, there exist strictly positive coordinates x with b · x = s and a · x < c exactly when signedAngleCriterion(s,c,b,a) holds. This includes an empty index type.",
                "The attainable-sum test follows by the signs of the terms in the sum. Starting with all coordinates one, scaling or adding a positive single coordinate achieves the required sum. The first two cap alternatives give a nonnegative point strictly below the cap, which can be mixed with a positive point at the same b-sum. The last two alternatives give a nonnegative direction of b-sum zero and negative a-sum. For necessity orient the equation to s ≥ 0. If a positive b-coordinate exists, choose a minimum ratio a_j/b_j over those coordinates. Absence of the four alternatives makes this slope a lower bound for a on every coordinate, and forces the cap to be at most the slope times s. This contradicts strict slack. If there is no positive b-coordinate, feasibility forces all b-coordinates and s to vanish, and absence of the alternatives forces a ≥ 0 and c ≤ 0."))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role,
        string statement, string? proof = null) =>
        Describe.Lean(DescribeId.Create("common-anchor-magnitude-" + declaration.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            proof is null ? Blocks(Paragraph(Text(statement))) :
                Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
