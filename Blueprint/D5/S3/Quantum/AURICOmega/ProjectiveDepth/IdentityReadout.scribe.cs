using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class IdentityReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/IdentityReadout";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One projective reading at the identity.", H("One projective reading at the identity"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-identity-endpoint-depth-optimum"),
                DeclarationHandle.Create(Owner + ".shared_word_identity_optimum"),
                H("The Bayes optimum for the identity preparation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For a single identity preparation the output records the left endpoint times the inverse of the right endpoint. The two depth laws are constant within each residue. The exact equal-prior optimum is 1/2 + p(2-3p)/4."))),
                DescribeRole.Theorem))));
}
