using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class AuxiliaryInertSharpDigitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local digit compatibility in the auxiliary inert tree",
        H("Local digit compatibility in the auxiliary inert tree"), Blocks(
            Describe.Lean(DescribeId.Create("wss-inert-digit-even"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix"),
                H("Even prefixes have a sharp upper digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both the marked and unmarked fixed parent must be filled by whole conjugate pairs after placing the forced fixed children. The upper cutoff is exactly the number of free children."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-odd"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix"),
                H("Odd prefixes have a sharp lower digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The corresponding forced fixed child counts are q and q minus one. Both allocations exist exactly from digit q minus one upward."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-scan"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct"),
                H("Two parity states decide all local allocations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q≥2, even M and radix M+q, the scan carries the prefix parity and decides the local feasibility conditions on the supplied digit list. The singleton case uses the separate marked-root condition. Constructing a finite tree from the local choices requires a further argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-trap"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum"),
                H("Every unmarked fixed parent pays for an incompatible level"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed parent either misses its level-one target or requires a child collision. The integer excess bound adds across all such parents. This is a conditional local model, not the existence of a Wall-Sun-Sun prime."))), DescribeRole.Theorem))));
}
