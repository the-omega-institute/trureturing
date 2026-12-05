using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class TensorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create()
    {
        var u = F.Id("u");
        var v = F.Id("v");
        var n = F.Id("n");
        var count = Call("wordPermCount", u, v);
        var wu = Call("wordWeight", u);
        var wv = Call("wordWeight", v);
        var choose = Call("ite", Equal(wu, wv),
            Multiply(Call("factorial", wu), Call("factorial", Subtract(n, wu))), D(0));
        var words = Call("Word", n);
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var statement = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("u"), words,
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("v"), words,
                    Equal(count, choose))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Count permutations between binary words and use the order-four entries in trace contractions.",
            H("Four-factor qubit tensor entries"),
            Blocks(Describe.Lean(DescribeId.Create("binary-word-permutation-count"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.wordPermCount_eq"),
                H("Permutations between binary words"), StatementSource.FromAuthor(Disp(statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A transport restricts to a bijection on the one positions and a bijection on the zero positions. Conversely the two bijections glue to a unique transport. The one positions must have the same size h in both words. The two bijection sets then have sizes h factorial and (n minus h) factorial, including empty colour classes.")),
                    Paragraph(Text("At order four, dividing the count by 24 gives the entry of the permutation average. Dividing by a further five gives the entry of the normalized fourth moment. In the trace of a product with a four-factor tensor, each term therefore pairs equal-weight words. The product of the four matrix entries can also be summed first against the weight of each outcome, giving the product of four ordinary trace pairings for that outcome."))),
                DescribeRole.Theorem))));
    }
}
