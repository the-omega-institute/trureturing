using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class SignedReadingContrastDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which signed differences can a third probe see at a prescribed mutual reading?",
        H("Signed three-point Gram reading contrasts"),
        Blocks(Describe.Lean(DescribeId.Create("attainable-signed-contrast"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/SignedReadingContrast.exists_signed_readings_iff"),
            H("Exact rational range with signed readings"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Write r for the mutual reading and d for the difference of the "
                    + "two probe readings. The weights (1, 1, 0) imply r ≥ −1 and the weights "
                    + "(1, −1, −d) imply d² ≤ 2(1 − r).")),
                Paragraph(Text("For the converse, use probe readings d/2 and −d/2. With weights "
                    + "(u, v, w) the form is the square of w + d(u − v)/2, plus (u + v)² "
                    + "with coefficient (1 + r)/2 and (u − v)² with coefficient "
                    + "(2(1 − r) − d²)/4. At r = 1 the difference must vanish. At r = 0 "
                    + "the signed form realizes d = 6/5."))),
            DescribeRole.Theorem)),
        []));
}
