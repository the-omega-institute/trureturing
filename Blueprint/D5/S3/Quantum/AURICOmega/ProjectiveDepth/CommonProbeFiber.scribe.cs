using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class CommonProbeFiberDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/CommonProbeFiber";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conjugation fibers of a probe", H("The conjugation fibers of a probe"), Blocks(
            Describe.Lean(DescribeId.Create("common-probe-fiber"),
                DeclarationHandle.Create(Owner + ".probe_fiber_iff"),
                H("Matching left and right labels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Two pairs produce the same projective reading exactly when their relative labels satisfy the conjugation match."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-three-probe-fiber"),
                DeclarationHandle.Create(Owner + ".orderThree_probe_fiber_by_right_residue"),
                H("Common groups of order three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The triples in a fiber visit each right residue once. The left residues follow a fixed orientation."))),
                DescribeRole.Theorem))));
}
