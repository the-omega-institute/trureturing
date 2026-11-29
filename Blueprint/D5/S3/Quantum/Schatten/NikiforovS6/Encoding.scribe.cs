using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class EncodingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Encoding";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite encodings of normalized sign data", H("Finite encodings of normalized sign data"), Blocks(
            Describe.Lean(DescribeId.Create("encoding-exists-core-code"),
                DeclarationHandle.Create(Module + ".exists_core_code"), H("exists_core_code"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Every normalized symmetric sign core has a 15-bit encoding."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-exists-type-code"),
                DeclarationHandle.Create(Module + ".exists_type_code"), H("exists_type_code"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A row whose first entry is one is encoded by its five remaining signs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-pack-bits-lt"),
                DeclarationHandle.Create(Module + ".pack_bits_lt"), H("pack_bits_lt"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Packing n bits gives a natural number below 2ⁿ."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-testbit-pack-bits"),
                DeclarationHandle.Create(Module + ".testBit_pack_bits"), H("testBit_pack_bits"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Reading any of the n positions returns the original bit."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-positions-complete"),
                DeclarationHandle.Create(Module + ".positions_complete"), H("positions_complete"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("For any pair of nonzero indices, the lower-right position table recovers one of the two orientations of that pair."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-type-vector-injective"),
                DeclarationHandle.Create(Module + ".type_vector_injective"), H("type_vector_injective"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Two different five-bit codes yield different normalized sign vectors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("encoding-core-matrix-symmetric"),
                DeclarationHandle.Create(Module + ".core_matrix_symmetric"), H("core_matrix_symmetric"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("Each coded six-by-six core is symmetric because the paired entries use the same bit."))), DescribeRole.Theorem))));
}
