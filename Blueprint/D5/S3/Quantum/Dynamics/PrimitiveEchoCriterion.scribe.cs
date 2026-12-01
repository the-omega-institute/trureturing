using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class PrimitiveEchoCriterionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Let v=c u be a nonzero integer seed with c a nonzero integer and u primitive. Equivalently, there is an integer vector h such that h·u=1. Fix integers A and B, with B odd and coprime to A. Starting from D=E=v, each gate sends D to CD and E to A²CE+B²JCE. The square integer control obeys CᵀC=2ᵏI for k≥0, and the integer matrix J may be chosen freely at each step. Write W for the finite gate words and L(w)=D(w)·E(w) for the complete terminal overlap.",
        H("Exact cancellation for an odd integer denominator"),
        Blocks(Describe.Lean(DescribeId.Create("primitive-echo-criterion"),
            DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PrimitiveEchoCriterion.zero_overlap_iff"),
            H("A zero-overlap word exists exactly when the denominator squared divides the primitive squared norm"),
            StatementSource.FromAuthor(Disp(Seq(Open, Exists, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("W"), Comma, Sp,
                F.Id("L"), Open, F.Id("w"), Close, Eq, D(0), Close, Sp, Iff, Sp, F.Id("B"), Caret, Grp(D(2)), Sp,
                Mid, Sp, Open, F.Id("u"), Sp, Cdot, Sp, F.Id("u"), Close))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Scaling the common seed by c multiplies each path by c and its terminal overlap by c². Work with the primitive vector u. At one gate the next overlap equals A²2ᵏ times the previous overlap plus an integer multiple of B². Since A and 2 are each coprime to B, divisibility by B² propagates backwards from zero terminal overlap to the initial value u·u.")),
                Paragraph(Text("Conversely, write u·u=B²t and choose an integer Bézout vector h with h·u=1. Use one gate with C=I and J=−A²t hhᵀ. The second arm then gains exactly −A²B²t h, so the overlap is A²(u·u)−A²B²t=0. This construction uses the freedom to choose any integer J, including a singular matrix.")),
                Paragraph(Text("If the denominator is even, take A=1, B=2, and u=(1,1,1,0). Use the control with rows (1,1,1,1), (1,1,−1,−1), (1,−1,1,−1), (1,−1,−1,1) and the return J=diag(0,−3,0,0). Its Gram scale is 4. The two output vectors are (3,1,1,−1) and (3,−11,1,−1), with zero overlap although the initial squared norm 3 is indivisible by 4. If A and B share a factor, A=B=3, u=(1), C=I and J=−I give a zero second arm while the primitive norm is 1. If c=0, even the empty word has zero overlap for A=1, B=3 and u=(1).")),
                Paragraph(Text("At A=1 and B=3 the primitive seed (1,2,2) has squared norm 9. Taking h=(1,0,0) yields a second arm (−8,2,2) in one step, and the direct arm stays at (1,2,2). The initial overlap is 9 and the final overlap is zero. For the primitive seed (1,1,1), the squared norm 3 is divisible by 3 but fails divisibility by 9, so every word has nonzero overlap. For (3,0,0) the squared norm is 9 while the primitive squared norm is 1, and cancellation is likewise impossible. The derivation and examples appear at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7311935354."))),
            DescribeRole.Theorem))));
}
