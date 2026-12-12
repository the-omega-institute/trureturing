using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GuptaSharpTwoPower;

internal sealed class GuptaSharpTwoPowerParityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Parity";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boolean step sets on the parity classes.",
        H("Boolean step sets on the parity classes"),
        Blocks(
            Describe.Lean(DescribeId.Create("indexparity"),
                DeclarationHandle.Create(Module + ".indexParity"), H("Parity of a half-index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reduce the half-index modulo two."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("stepindicator"),
                DeclarationHandle.Create(Module + ".stepIndicator"), H("Step-set indicator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational indicator is one on the finite step set and zero elsewhere."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("paritystepsets"),
                DeclarationHandle.Create(Module + ".ParityStepSets"), H("Parity step sets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each same-parity block uses a symmetric difference step set that excludes zero. Either step set may be empty. The cross block uses difference and sum step sets whose occupied parities are disjoint, and the reverse cross block is its transpose."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-parity-step-sets"),
                DeclarationHandle.Create(Module + ".exists_parity_step_sets"), H("Boolean parity decomposition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum and difference of the two half-indices run through all pairs of equal parity. If one kernel varies on a parity, the Boolean condition forces the other to be constant on that parity. Absorbing the constant gives the indicated step sets."))), DescribeRole.Theorem))));
}
