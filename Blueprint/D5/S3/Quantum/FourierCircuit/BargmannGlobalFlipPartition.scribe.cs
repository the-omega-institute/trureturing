using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class BargmannGlobalFlipPartitionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complete multipartite support and profile constraints from local flip laws.",
        H("Complete multipartite support and profile constraints from local flip laws"),
        Blocks(
            Describe.Lean(DescribeId.Create("global-flip-partition"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.global_flip_partition"),
                H("The active edge labels have one class and the zero relation is an equivalence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a symmetric edge label L with zero diagonal and symmetric ordered Born profile P, assume every triangle forbids a singleton active edge, any two incident nonzero labels agree, and across a triangle with one zero edge the two nonzero edges incident at the other vertex have equal Born profiles. Then all nonzero labels coincide, the zero relation is an equivalence, and the profile is constant between two distinct equivalence classes. The nonzero support is complete multipartite."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("opposite-pair-prevents-triple"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.opposite_pair_prevents_triple"),
                H("An opposite-oriented conjugate pair prevents the third nontrivial flip"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the scalar field setting with i²=−1 and i≠0, the first two factors h+ik and h−ik have nonzero product h²+k². Swapping their orientations in both products cannot compensate conjugating the third factor g+il when l≠0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("not-all-cyclic"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.not_all_cyclic"),
                H("Three of the required cyclic orientations on four vertices already contradict each other"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six booleans encode oriented edges in increasing vertex order. The three displayed cyclic triangle equations at a common vertex contradict each other. The attachment of the local complex factor identities to the global Galois character action and the general physical MUB6 problem remains a separate mathematical obligation."))), DescribeRole.Theorem))));
}
