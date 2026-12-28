using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class PrimaryGoldenRamificationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PrimaryGoldenRamification", H("PrimaryGoldenRamification exact theorem scope"), Blocks(
            Describe.Lean(DescribeId.Create("scale-two-commutator"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.scale_two_commutator"),
                H("Scale two commutator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal affine commutator extracts a translation for an invertible multiplier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("translated-multiplier-commutator"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.translated_multiplier_commutator"),
                H("Translated multiplier commutator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A translated tame multiplier forces its corresponding translation through the affine commutator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-coordinate-split"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.affine_coordinate_split"),
                H("Affine coordinate split"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact algebraic separation of a translation and multiplier in affine coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("multiplier-forces-translation"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.multiplier_forces_translation"),
                H("Multiplier forces translation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal coordinate implication for the multiplier and translation projection."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("discriminant-row-inverts"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.discriminant_row_inverts"),
                H("Discriminant row inverts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The triangular discriminant row isolates a relative break parameter by exact arithmetic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclotomic-herbrand-prefix"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.cyclotomic_herbrand_prefix"),
                H("Cyclotomic herbrand prefix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Explicit finite cyclotomic prefix sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-radical-jump"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.relative_radical_jump"),
                H("Relative radical jump"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact algebraic Herbrand reparameterization of a primary radical jump."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("relative-discriminant-closed"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.relative_discriminant_closed"),
                H("Relative discriminant closed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Geometric sum for the explicit relative discriminant arithmetic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("character-discriminant-summand"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification.character_discriminant_summand"),
                H("Character discriminant summand"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The character multiplicity times conductor gives the relative discriminant summand."))), DescribeRole.Theorem))));
}
