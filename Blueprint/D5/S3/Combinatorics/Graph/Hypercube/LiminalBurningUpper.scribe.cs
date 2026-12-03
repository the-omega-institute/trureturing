using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Hypercube;

internal sealed class LiminalBurningUpperDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/bonato2025liminalburning");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With persistent eligibility and capacity at least two, the Arsonist wins by round n minus one whenever the cube dimension n is at least seven.",
        H("An Arsonist strategy for dimensions at least seven"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-k-upper"),
                DeclarationHandle.Create(Module + ".fixed_k_upper"),
                H("Uniform upper bound at capacity at least two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                        "Translate the first ignition to the empty set. The remaining possible survivors are "
                        + "controlled by the top ranks of the Boolean cube. The proof tracks the Hamming balls "
                        + "grown by earlier ignitions and uses distance inequalities on the eligible sources. At "
                        + "the penultimate decision, at most one eligible candidate can delay completion under the "
                        + "active history constraints, so the Saboteur cannot force that candidate when two fresh "
                        + "vertices are required."))),
                DescribeRole.Theorem))));
}
