using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisRoutingTermDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingTerm";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition, halfword exchange and axis cycling have independent deletion obstructions.",
        H("Deleting an operation from the three-axis word language"),
        Blocks(
            Paragraph(Text("A term is fixed before its inputs are given and may use any fixed twelve-bit word as a literal. Composition acts on affine words, halfword exchange interchanges scale and shift, and the routing gate applies one fixed axis permutation to both halves. For the three-cycle, the output axes zero, one, and two read the input axes two, zero, and one.")),
            Describe.Lean(
                DescribeId.Create("without-composition"),
                DeclarationHandle.Create($"{Module}.xor_not_represented_without_comp"),
                H("Deleting composition prevents binary XOR"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With only unary operations above its leaves, a term is constant or depends on one input. Packed XOR returns zero on the pair (0,0) and one on both (1,0) and (0,1). Thus it depends on both input words."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("without-halfword-exchange"),
                DeclarationHandle.Create($"{Module}.swap_not_represented_without_swap"),
                H("Deleting halfword exchange preserves agreement of the high halves"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Composition multiplies scales and axis cycling only permutes their digits. The input codes 0 and 1 have the same high half. Halfword exchange sends them to 0 and 64, which have different high halves."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("without-axis-routing"),
                DeclarationHandle.Create($"{Module}.cycle_not_represented_without_route"),
                H("Deleting the cycle isolates every axis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Composition and halfword exchange preserve agreement on both digits of each axis. Codes 0 and 16 agree on axis zero. The cycle sends them to 0 and 1, which differ on that axis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exchange-first-two"),
                DeclarationHandle.Create($"{Module}.cycle_not_represented_with_first_two_exchange"),
                H("Exchanging the first two axes leaves axis two isolated"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With the routing gate fixed to exchange axes zero and one, every term still preserves agreement on both digits of axis two. Codes 0 and 4 agree on axis two, while cycling sends them to 0 and 16. The deletion results show that each operation is necessary within the proposed set for expressing all finite-arity word functions. Full expressibility requires a separate construction."))),
                DescribeRole.Theorem))));
}
