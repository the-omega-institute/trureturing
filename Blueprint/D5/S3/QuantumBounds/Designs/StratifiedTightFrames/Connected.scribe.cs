using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesConnectedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Connected.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact permutation-invariant families of real unit norm tight frames.",
        H("Stratified Tight Frames Connected"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesconnected-compactinvariantofgenerators"),
                DeclarationHandle.Create(Prefix + "compactInvariantOfGenerators"),
                H("compactInvariantOfGenerators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A continuous finite group action admits a compact, path-connected invariant subset when the base point joins a fixed point for each generator."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesconnected-crossswapsgenerate"),
                DeclarationHandle.Create(Prefix + "crossSwapsGenerate"),
                H("crossSwapsGenerate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Swaps between two nonempty sets generate the full permutation group of their disjoint union."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesconnected-exists-isometrymotion"),
                DeclarationHandle.Create(Prefix + "exists_isometryMotion"),
                H("exists_isometryMotion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In real dimension at least two, a continuous motion of isometries sends one given unit vector to another starting at the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesconnected-relabel"),
                DeclarationHandle.Create(Prefix + "relabel"),
                H("relabel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The permutation action on a vector family precomposes by the inverse label permutation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratifiedtightframesconnected-compactinvariantframes"),
                DeclarationHandle.Create(Prefix + "compactInvariantFrames"),
                H("compactInvariantFrames"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a finite-dimensional real inner product space of dimension greater than one, take an orthonormal basis and a real vector UNTF indexed by two nonempty finite label sets. Their concatenation lies in a compact, path-connected family of real vector UNTFs invariant under all permutations of the disjoint union."))),
                DescribeRole.Theorem))));
}
