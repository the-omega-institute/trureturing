using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonMacroscopicCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a fixed number of vertices removes only a linear number of crossing pairs.",
        H("Thinning a host with robust macroscopic cuts"),
        Blocks(
            Paragraph(DefinitionDsl.Text("For each n let νₙ be any probability law on host pair statuses and read Hₙ from its stage-one cut. Fix real γ, positive ρ, and natural r. Mₙ is the event that some side with both sides of size at least γn has fewer than ρn² host crossing edges. Bₙ is the event that a side of the same size has at most r external neighbors after thinning the host independently at probability pₙ. Write Ber(pₙ) for the product law of the independent retention marks.")),
            Describe.Lean(
                DescribeId.Create("graphon-macroscopiccuts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts.sampledHost_macroCut_prob_tendsto_zero"),
                H("Thinning a host with robust macroscopic cuts"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(Rho, Sp, Gt, Sp, D(0), Comma, Sp, Forall, Sp, FormulaDsl.Id("n"), Comma, Sp, D(0), Sp, Le, Sp, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Sp, Le, Sp, D(1), Comma, Sp, Open, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Sp, Ge, Sp, Log, Open, FormulaDsl.Id("n"), Close, Slash, Open, D(2), FormulaDsl.Id("n"), Close, Sp, FormulaDsl.Id("eventually"), Close, Comma),
                Seq(Nu, Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("M"), Underscore, FormulaDsl.Id("n"), Close, To, D(0), Sp, Implies, Sp, Open, Nu, Underscore, FormulaDsl.Id("n"), Sp, Times, Sp, FormulaDsl.Id("Ber"), Open, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Close, Close, Open, FormulaDsl.Id("B"), Underscore, FormulaDsl.Id("n"), Close, To, D(0), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Deleting a fixed number of vertices removes only a linear number of crossing pairs. The host supplies quadratically many crossing edges before thinning. Priority thinning and a union bound over the cut and deletion choices then give vanishing failure probability."))),
                DescribeRole.Theorem)),
        []));
}
