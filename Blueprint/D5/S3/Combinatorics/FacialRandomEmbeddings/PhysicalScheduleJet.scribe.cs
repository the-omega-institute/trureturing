using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class PhysicalScheduleJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical schedule leading jet identification", H("Physical schedule leading jet identification"), Blocks(
            Describe.Lean(DescribeId.Create("four-slot-physical-jet-identification"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet.four_slot_physical_jet_identification"),
                H("Four padded slots determined by the actual-derived logarithmic jet"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The physical-derived cubic leading-jet expression uses the actual protected noncap inventory coefficients. Equality of the four-slot product jets and the total excess implies equality of the padded excess multisets, by exact log additivity, four power sums and roots of the recovered quartic. The subsequent actual monic reverse-jet theorem identifies this algebraic expression with the top three coefficients of every literal size polynomial."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-monic-reverse-jet"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet.actual_monic_reverse_jet"),
                H("Actual literal monic reverse polynomial realizes the first three jet coefficients"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each nonnegative excess, the exact leading three coefficients of the literal monic normalized size polynomial coincide with the physical cubic jet. The proof derives raw near-diagonal weights from the actual positive polynomial and uses a reflected falling-factorial recurrence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-four-slot-polynomial-identification"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet.actual_four_slot_polynomial_identification"),
                H("Actual four-slot schedule polynomial identifies the padded excess multiset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality of actual monic literal schedule polynomials and total excess forces equality of the four padded excess multisets. The proof consumes the actual reverse-jet attachment and exact algebraic jet recovery."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("monic-size-degree"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalScheduleJet.monicSize_degree"),
                H("Actual literal monic normalization has exact excess degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual normalized literal size polynomial is monic and has degree exactly its excess. This existing proof supplies the degree bounds used by the separate all-order reflected recurrence, without a parallel weaker proof."))), DescribeRole.Theorem))));
}
