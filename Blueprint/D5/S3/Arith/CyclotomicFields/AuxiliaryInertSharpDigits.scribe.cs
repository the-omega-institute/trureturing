using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class AuxiliaryInertSharpDigitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local digit compatibility in the auxiliary inert tree",
        H("Local digit compatibility in the auxiliary inert tree"), Blocks(
            Describe.Lean(DescribeId.Create("wss-inert-digit-even"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix"),
                H("Even prefixes have a sharp upper digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With even M, both fixed-parent allocations exist exactly when the digit r is at most M."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-odd"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix"),
                H("Odd prefixes have a sharp lower digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For even M, q≥1 and a legal digit r<M+q, the two forced fixed-child counts are q and q−1. Both allocations exist exactly when r≥q−1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-scan"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct"),
                H("Two parity states decide all local allocations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q≥2, even M and radix M+q, the scan carries the prefix parity and decides the local feasibility conditions on the supplied digit list. The singleton case uses the separate marked-root condition. Constructing a finite tree from the local choices requires a further argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-trap"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum"),
                H("Every unmarked fixed parent pays for an incompatible level"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For even M and each bin with even occupancy k and nonnegative child-collision cost c, assume c=0 implies k≤M. The summed integer excess is then at least twice the number of bins."))), DescribeRole.Theorem))));
}
