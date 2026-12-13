using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonSampledHostCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dyadic step approximation and simultaneous empirical cell-count control transfer the fractional cut gap to all balanced vertex sets.",
        H("Macroscopic cuts in a sampled graphon host"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let Hₙ be the graphon host obtained from n independent uniform types and independent threshold marks on distinct unordered pairs. Mₙ(γ,ρ) is the event that a cut with both sides of size at least γn has fewer than ρn² host crossing edges. The graphon is measurable for the Borel product structure and connected through the positive crossing-integral condition.")),
            Describe.Lean(
                DescribeId.Create("graphon-sampledhostcuts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/SampledHostCuts.graphonHost_badCut_tendsto_zero"),
                H("Macroscopic cuts in a sampled graphon host"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("W"), Sp, Colon, Sp, FormulaDsl.Id("I"), Caret, D(2), To, Sp, FormulaDsl.Id("I"), Comma, Sp, FormulaDsl.Id("Symmetric"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, FormulaDsl.Id("Measurable"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, FormulaDsl.Id("Connected"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, GammaLower, Sp, Gt, Sp, D(0)),
                Seq(Implies, Sp, Exists, Sp, Rho, Sp, Gt, Sp, D(0), Comma, Sp, Lim, Underscore, Grp(FormulaDsl.Id("n"), To, Infty), Sp, FormulaDsl.Id("P"), Underscore, FormulaDsl.Id("W"), Open, FormulaDsl.Id("M"), Underscore, FormulaDsl.Id("n"), Open, GammaLower, Comma, Rho, Close, Close, Eq, D(0), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Dyadic step approximation and simultaneous empirical cell-count control transfer the fractional cut gap to all balanced vertex sets. Conditional edge concentration then transfers the weighted cut bound to the actual host."))),
                DescribeRole.Theorem)),
        []));
}
