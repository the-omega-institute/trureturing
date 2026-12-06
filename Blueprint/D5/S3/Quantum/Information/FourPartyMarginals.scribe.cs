using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information;

internal sealed class FourPartyMarginalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Information/FourPartyMarginals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Zhang-Yeung defect is evaluated on actual four-party marginals.", H("Four Party Density Entropies"),
        Blocks(
            Paragraph(Text("A, B, C, D are arbitrary finite carriers. Each displayed entropy is the project natural-log entropy of a reduceState marginal, with its tensor-coordinate permutation defined explicitly. The defect is I(A:B)+I(A:CD)+3 I(C:D|A)+I(C:D|B)-2 I(C:D). Defining it makes no assertion of nonnegativity for unrestricted quantum states.")),
            Result("defect", "zhangYeungDefect", "The entropy defect", "Mutual and conditional mutual informations are expanded using the actual A, B, C, D, AB, AC, AD, BC, BD, CD, ACD and BCD density marginals. The final theorem restricts the input state to the AD-classical family.",
                Disp(Seq(Call("Delta", Rho), Sp, Eq, Sp, Call("ZY", Rho)))),
            new DocumentBlock.Section(H("Ordinary Zhang–Yeung for three pure product branches"), Blocks(
                Paragraph(Text("Use Fanizza's labels A, B, C, D, corresponding to C, D, A, B in the definition above. Let the state be a mixture of three pure product branches with probabilities p₁, p₂, p₃. For each edge ij between branches put κ_ij = p_i p_j log(p_i/p_j)/(p_i−p_j), with value p_i at equal positive weights and zero if either weight vanishes.")),
                Paragraph(Text("If the nine overlap magnitudes at A, B and C are at most 39/80, then the ordinary Zhang–Yeung gap is at least 1/2000 times the sum of their squared magnitudes weighted by κ_ij. This holds for all phases, arbitrary branch kets at D and all preparation weights. The estimate enlarges the earlier uniform radius 3/8.")),
                Paragraph(Text("The nonzero spectrum of each marginal is the spectrum of its weighted three by three Gram matrix. The equal-trace log-determinant integral expands into closed walks. Zero winding contributes nonnegatively. For the remaining walks, a sharp integrated pair-moment estimate and the positive Gram determinant at D bound the absolute contribution by length. The counts of winding walks and the tail admit an exact rational certificate.")),
                Paragraph(Text("The integrated triangle bound also allows independent strong overlaps in [4/5,9/10], with a different strong edge at each of A, B and C and all six remaining overlaps at most 3/20. The gap is at least (186061/4180000) times the sum of the κ_ij. The unrestricted three-branch inequality remains open. The analytic proofs and formalization targets are in request #1431.")))))));

    private static DocumentBlock Result(string id, string declaration, string title,
        string text, Formula formula) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Module + declaration), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Definition);
}
