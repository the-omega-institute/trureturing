using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class GoldenUnitTopBlockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Golden global-unit norm from the top rotation block",
        H("Golden global-unit norm from the top rotation block"), Blocks(
            Describe.Lean(DescribeId.Create("wild-golden-unit-top-rotation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenUnitTopBlock.golden_unit_norm_iff_top_rotation"),
                H("The top residue rotation power detects the actual integral-unit norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a torsion-free integral unit lattice with saturated fixed generator, the residue of the generator is nonzero. The actual integral rotation orbit sum reduces to the residue orbit operator, and the geometric sum identity in prime characteristic identifies it with the top power of rotation minus identity. A nonzero value occurs precisely when an integral unit has norm exponent prime to the residue prime. Together with the known norm exponent of the base unit itself, Bezout gives a unit of norm exponent one.")),
                    Paragraph(Text("When nonzero, the operator has exactly the span of the reduced golden generator as range, with reflection acting as negation. An arbitrary nonzero shorter rotation power is not the criterion. The source keeps the actual orbit reduction and integral norm exponent and does not replace them with a class-group rank or a local field norm."))),
                DescribeRole.Theorem))));
}
