using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Cayley;

internal sealed class CayleyReachabilityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.";
    private static LibraryNoteRef CapProduct =>
        LibraryNoteRef.Create("D5/L/LieTheory/faroukigentilimoonstoppato2019quaternioncaps");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact round-distance budgets for signed quaternion Cayley steps.",
        H("Signed Quaternion Cayley Reachability"),
        Blocks(
            Describe.Lean(DescribeId.Create("quaternion-cayley-chart"),
                DeclarationHandle.Create(Owner + "chart"), H("Cayley coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pure quaternion with squared norm s has Cayley numerator with scalar coordinate 1 minus s and twice its imaginary coordinates. The common denominator is 1 plus s."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quaternion-cayley-lift"),
                DeclarationHandle.Create(Owner + "lift"), H("Signed unit Cayley step"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over the reals the Cayley lift has norm one. Its round angle from the identity is twice the arctangent of the norm of the pure input."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quaternion-cayley-reunion"),
                DeclarationHandle.Create(Owner + "reunion_iff"), H("Exact common-endpoint condition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(CapProduct),
                Blocks(Paragraph(Text("Two signed unit quaternions can reach a common endpoint using independently chosen lists of d left Cayley factors with input norms bounded by r if and only if their round distance is at most 4 d times arctan r, for positive d.")),
                    Paragraph(Text("The triangle inequality bounds each endpoint displacement by the sum of its step angles. For the converse, choose an axis in the signed polar form of the relative quaternion and split its round angle equally among the two paths. The factors on the second path are the inverses of those on the first path."))),
                DescribeRole.Theorem))));
}
