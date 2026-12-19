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
                H("Any two active edge labels coincide and the zero relation is an equivalence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a symmetric edge label L with zero diagonal and symmetric ordered Born profile P, assume every triangle forbids a singleton active edge, any two incident nonzero labels agree, and across a triangle with one zero edge the two nonzero edges incident at the other vertex have equal Born profiles. Then all nonzero labels coincide, the zero relation is an equivalence, and the profile is constant between two distinct equivalence classes. The nonzero support is complete multipartite."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("opposite-pair-prevents-triple"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.opposite_pair_prevents_triple"),
                H("An opposite-oriented conjugate pair prevents the third nontrivial flip"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a characteristic-zero field with i²=−1, i≠0, and h²+k²≠0, suppose the original product and the product with all imaginary signs reversed equal a common T. The first two factors h+ik and h−ik have product h²+k². Their opposite orientations cannot compensate conjugating the third factor g+il when l≠0."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("not-all-cyclic"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition.not_all_cyclic"),
                H("Three of the required cyclic orientations on four vertices already contradict each other"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six booleans encode orientations of 01, 02, 03, 12, 13 and 23. The required cyclic orientations of triangles 012, 013 and 023 contradict each other. The application to a fully active uniform-profile four-site chart requires a derivation of these orientation equations. The attachment of the local complex factor identities to the global Galois character action and the general physical MUB6 problem remains a separate mathematical obligation."))), DescribeRole.Theorem))));
}
