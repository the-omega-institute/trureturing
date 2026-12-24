using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class BooleanBlockClassInclusionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanBlockClassInclusion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact containment of whole-function classes realized from one Boolean summary per indexed block.",
        H("Inclusion of Boolean Block Function Classes"),
        Blocks(
            Describe.Lean(DescribeId.Create("boolean-block-restriction"),
                DeclarationHandle.Create(Owner + "blockInput"), H("Restricting an input to a block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An input assigns a Boolean value to each position. A map from positions to block labels specifies which positions are read by each block."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("boolean-block-realizes"),
                DeclarationHandle.Create(Owner + "Realizes"), H("One bit per block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each block emits one Boolean value from its restricted input. An arbitrary outer function reads the tuple of these values. The representation must be correct on the full input cube."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("boolean-block-singleton-refinement"),
                DeclarationHandle.Create(Owner + "SingletonRefinement"), H("Refinement by singleton blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each new nonempty block is contained in one old block. An old block with two or more new blocks in it requires every such new block to be a singleton."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("boolean-block-inclusion-iff"),
                DeclarationHandle.Create(Owner + "inclusion_iff"), H("Exact criterion for universal containment"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For arbitrary position and block label types and an output type with three distinct values, inclusion of the old realized class in the new one is equivalent to refinement by splitting entire blocks into singletons. Empty indexed blocks are allowed.")),
                    Paragraph(Text("If a new block merges two positions from different old blocks, two old block messages can isolate three different outputs by changing only those positions. One Boolean summary of the merged block allows at most two outputs with the exterior fixed. For a split old block with a nonsingleton new piece, an exterior position of the same old block can select either of two positions in that piece. The three choices of local input are distinguished by exterior tests, leaving a one-bit obstruction even when the target uses two output values.")),
                    Paragraph(Text("For sufficiency, an intact block sends its old bit, and a singleton part of a split block sends its input value. The outer function can reconstruct all old bits, including each empty block's constant value. The use of the full product permits both fixed exteriors and independent tests. The three-output hypothesis is needed for the general merge obstruction. With only Boolean outputs a single block containing all positions can compute any target."))),
                DescribeRole.Theorem),
            Paragraph(Text("For surjective block labels on finite block types of the same size, containment gives a surjection from the new labels to the old ones. Equal cardinality makes it bijective, so the blockings coincide up to renaming.")))));
}
