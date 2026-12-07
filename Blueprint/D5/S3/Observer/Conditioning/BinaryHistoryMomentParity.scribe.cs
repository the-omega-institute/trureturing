using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class BinaryHistoryMomentParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When two stationary click laws agree on their first moments, what pattern reveals their next unmatched moment?",
        H("The first unmatched raw moment is read by failure parity"),
        Blocks(
            Paragraph(Text("Given a stationary law on a hidden success probability x in [0,1], write M(k)=E[xᵏ], with M(0)=1. At each gap an independent coin retains the hidden value with probability r in [0,1], or draws it afresh from the same law. All coins, fresh draws and the initial state are mutually independent. Emissions are independent Bernoulli observations conditional on the entire hidden trajectory. This gives an unnormalized filter on raw moments. Observing success sends a sequence S(k) to S(k+1); failure sends it to S(k)−S(k+1). After either observation, call its new sequence A. The following transition sends it to rA(k)+(1−r)A(0)M(k).")),
            Paragraph(Text("Starting from S=M and iterating in chronological order, let P_M(b,w) be the mass for a final bit b after an earlier word w of length m. Internally w lists the most recent bit first, and the filter processes its tail before its head. Denote the full length by n=m+1 and the number of failures among b and w by f. Assume the real moment sequences satisfy M(i)=N(i) for every integer 0≤i<n. The identity holds for arbitrary real r. The recurrence has its probability interpretation for normalized stationary moment sequences and physical r as above.")),
            Describe.Lean(DescribeId.Create("word-parity"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/BinaryHistoryMomentParity.word_parity"),
                H("Exact signed word difference from matching lower moments"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open,Forall,Sp,F.Id("i"),Comma,D(0),Le,Sp,F.Id("i"),Lt,F.Id("n"),Rightarrow,Sp,F.Id("M"),Open,F.Id("i"),Close,Eq,F.Id("N"),Open,F.Id("i"),Close,Close,Rightarrow,Sp,
                    F.Id("P"),Underscore,F.Id("M"),Minus,F.Id("P"),Underscore,F.Id("N"),Eq,
                    Open,Minus,D(1),Close,Caret,F.Id("f"),F.Id("r"),Caret,Grp(F.Id("n"),Minus,D(1)),
                    Open,F.Id("M"),Open,F.Id("n"),Close,Minus,F.Id("N"),Open,F.Id("n"),Close,Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Assume M(i)=N(i) for every 0≤i<n. For the moment k after m earlier bits, the filter uses only indices through k+m. For k>0 the first unmatched term at that index has coefficient rᵐ times the product of the signs of the earlier observations. An induction proves both statements. The stationary redraw multiplies an observed mass by a lower stationary moment, and both factors agree at the relevant degrees. The retained contribution shifts the index upward, adding one sign for a failure. The last observation contributes its sign without another transition.")),
                    Paragraph(Text("For physical laws the sum of absolute differences over all 2ⁿ words is 2ⁿ times the common magnitude. Dividing by two gives the total variation distance, and parity groups positive and negative differences. A related worked example uses two n-point preparations on the same circle rotated by π/n and the readout x=(1+cos θ)/2. The accompanying calculation uses a Chebyshev polynomial to bound the first unmatched stationary moment and unit-root averaging to attain the bound for these particular angular preparations. https://github.com/the-omega-institute/trureturing/issues/38242#issuecomment-7339372644"))),
                DescribeRole.Theorem))));
}
