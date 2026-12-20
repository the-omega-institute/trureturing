using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class PrimitiveNormWitnessTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Primitive marked-norm witness transfer",
        H("Primitive marked-norm witness transfer"), Blocks(
            Describe.Lean(DescribeId.Create("wild-golden-primitive-norm-witness-transfer"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimitiveNormWitnessTransfer.primitive_norm_witness_transfer"),
                H("Transport of a corrected norm witness scales its quotient class by the supplied coefficient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The ideal transport descends modulo the sum of principal and rotation-invariant ideals. The assumed exponent relation m h = k m′ with k nonzero sends the chosen corrected class to k times the target class. A natural multiple t is killed exactly when the target additive order divided by its gcd with k divides t. The theorem assumes compatibility of ideal transport, norm and rotation, and a divisor-level receiving-layer Hilbert 90 condition.")),
                    Paragraph(Text("The difference of two norm witnesses for the same exponent has norm zero in additive notation. The receiving-layer correction makes the two potentials equal in the specified quotient. Identifying the quotient with a localized class group requires the corresponding invariant and principal ideal calculations."))),
                DescribeRole.Theorem))));
}
