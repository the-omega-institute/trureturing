using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Instruments;

internal sealed class ConjugatePilotRadiusDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At phase +α or −α, one acquisition sees the moment Z of the stay and two directed swaps, while a second sees its conjugate. Each acquisition mixes its signal with the labelled +i and −i pilots. The four order-two Gram determinants are population readings, each measured with an absolute error of at most e. For a setup P, let w be an ordered pair of admissible swap laws, one for each phase. Write pairRead(P,w) for the pair of their four-minor tables. Fits(e,v) means a single labelled table lies within e of every entry of both tables in v.",
        H("Calibrated phase discrimination"),
        Blocks(Describe.Lean(DescribeId.Create("two-gain-error-radius"),
            DeclarationHandle.Create("D5/S3/Quantum/Instruments/ConjugatePilotRadius.sharp_error_radius"),
            H("Exact common-report threshold for four pilot minors"),
            StatementSource.FromAuthor(Disp(Seq(Open,Exists,Sp,F.Id("w"),Comma,Sp,F.Id("Fits"),Open,F.Id("e"),Comma,Sp,F.Id("pairRead"),Open,F.Id("P"),Comma,F.Id("w"),Close,Close,Close,Sp,Iff,Sp,F.Id("R"),Sp,Le,Sp,F.Id("e")))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Let g,k>0 be the two gains, δ∈[0,1] the maximum total swap mass and ±β the two swap arguments. Assume sin β, sin α and cos α are nonnegative and C=1−δ(1−cos β)≥0. Write A=C sin α and B=δ sin β cos α. The exact threshold is R=max{gkA/(g+k), g(A−B)/2, k(A−B)/2}. A common ordered record exists at equality. In particular, g=1 and k=4/5 give 4A/9 when B≥A/9. If B=0 the larger gain sets R=max(g,k)A/2.")),
                Paragraph(Text("A law of mass m and imbalance b has moment Z=1−m(1−cos β)+ib sin β, with |b|≤m≤δ. For acquisition gain h equal to g or k, each diagonal entry of its moment matrix is (1+h)/2 and its first complex moment is (hU±i)/2, with U the rotated signal. Subtracting the two pilot minors cancels the squared modulus. For two fitted laws the mean of their real parts is at least C, and half their difference in imaginary part times cos α lies in [−B,B]. Let A′ be the two fitted real parts averaged and multiplied by sin α. Their projected imbalance z obeys |A′+z|≤2e/g and |A′−z|≤2e/k. Intersecting these two intervals with [−B,B] gives the three terms in the threshold evaluated at A′. All three terms are nondecreasing in A′, and A′≥A. The threshold at A can use a different imbalance.")),
                Paragraph(Text("For attainment choose both laws at mass δ with opposite imbalances. Their central minors agree, and the midpoint table fits both hypotheses. If sin β cos α vanishes, the construction takes zero imbalance. The underlying two-pilot example is recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7319349579."))),
            DescribeRole.Theorem))));
}
