using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class ThreeBitPhaseConeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which three-site decay rates agree with the six lower-order rates of a three-bit phase process?",
        H("Recovering the seven phase weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-bit-phase-cone-inverse"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/ThreeBitPhaseCone.phase_spectrum_iff"),
                H("Four lower bounds and three upper bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Index both decay rates (a,b,c,d,e,f,t) and phase weights (u,v,w,x,y,z,k) by the nonzero three-bit words in increasing binary order. All fourteen inputs are real. A rate sums the weights whose masks have odd binary dot product with its index. In the diagonal phase jump model a weight is twice the jump intensity, because a sign reversal changes a coherence by twice its value.")),
                    Paragraph(Text("For each mask, subtract the sum of the first six rates with even dot product from the sum with odd dot product. Call the difference A. The seven equations with nonnegative weights hold exactly when each odd-population mask satisfies t ≥ −A with weight (A+t)/4 and each even-population mask satisfies t ≤ A with weight (A−t)/4. The four lower and three upper inequalities can be incompatible, coincide at a single point or admit a whole interval.")),
                    Paragraph(Text("Each mask contributes to four rates. Two distinct masks contribute together to exactly two. Thus taking the signed sum over all seven rates cancels every other weight and gives four times the selected one. Substitution reconstructs all the rates and the bounds guarantee nonnegativity. With the first six rates equal to one, the last rate ranges from zero to two. At time log 2 the three-site retention therefore ranges from one quarter to one. This is a constraint on the generator in the specified model. A single completely positive output map alone supplies no such inverse."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-bit-phase-cone-completion"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Dephasing/ThreeBitPhaseCone.phase_completion_iff"),
                H("The attainable interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary six real rates and any proposed seventh rate, nonnegative phase weights exist exactly when that proposal lies between the largest lower bound and the smallest upper bound. Necessity follows by projecting away the weights in the inverse calculation. For sufficiency choose all seven inverse coordinates together. This construction works at both endpoints of every nonempty interval, including a singleton."))),
                DescribeRole.Theorem)
        ), []));
}
