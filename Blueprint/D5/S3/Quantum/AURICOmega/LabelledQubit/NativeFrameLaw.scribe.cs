using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class NativeFrameLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight signed quaternion vertices form each of the three frames. Every bilateral gate permutes these frames, and the throat exchanges the two half-integer frames. Reading the inverse of the accumulated permutation at the axis frame gives the acting row.",
        H("The native action on the three vertex frames"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gate-frame-image"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_frame_image"),
                H("Frame permutation of a bilateral gate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The image of all eight signed vertices of any frame under a given bilateral gate is the entire signed vertex set of the frame selected by its permutation."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("beat-frame-image"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beat_frame_image"),
                H("Adding the throat"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Applying the gate and then the throat transports each signed frame by the composite permutation."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("product-frame-image"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.product_frame_image"),
                H("Transport along a finite gate word"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The chronological action of any finite list carries the full signed vertex set of the initial frame onto the frame selected by the product permutation."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("productperm-append-symm"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.productPerm_append_symm"),
                H("Updating the inverse frame"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("After adjoining a new gate at the end of a word, its inverse beat acts first in the inverse permutation, followed by the inverse product for the old word."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gatematrix-mulvec-coord"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gateMatrix_mulVec_coord"),
                H("Coordinates of a bilateral gate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every rational quaternion, multiplying its coordinate vector by the native gate matrix gives the coordinates of the bilateral action."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("beatmatrix-mulvec-coord"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.beatMatrix_mulVec_coord"),
                H("Coordinates of a complete beat"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying the same vector by the throat matrix times the gate matrix gives the coordinates after the bilateral action and the throat."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gate-axis-preimage-count"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.gate_axis_preimage_count"),
                H("The three inverse fibres"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among the 64 addresses the preimage of the axis under the gate permutation is the axis for 32 addresses. Each of the two half-integer frames occurs for 16."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("conditional-row-count"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_row_count"),
                H("Counting the next acting row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any prescribed inverse frame permutation, a fresh beat selects the previous acting row for 32 addresses and each other row for 16. The throat fixes the axis frame."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("conditional-rowweight"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.conditional_rowWeight"),
                H("Probability of one transition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Dividing the address count for a specified next row by 64 gives the row transition weight from the previous acting row."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prefixmass-eq-rowlaw"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeFrameLaw.prefixMass_eq_rowLaw"),
                H("Cylinder probabilities"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any prior permutation and any length, recursion over the 64 fresh addresses assigns a prescribed finite row word its cylinder probability under the conditional row law. The empty word has mass one."))), DescribeRole.Theorem))));
}
