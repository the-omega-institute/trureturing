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
        var count = Call("permCount", u, v);
        var wu = Call("weight", u);
        var wv = Call("weight", v);
        var choose = Call("ite", Equal(wu, wv),
            Multiply(Call("factorial", wu), Call("factorial", Subtract(D(4), wu))), D(0));
        var words = Call("FourWord");
        var statement = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("u"), words,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("v"), words,
                Equal(count, choose)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Count permutations between four-bit words and use their matrix entries in trace contractions.",
            H("Four-factor qubit tensor entries"),
            Blocks(Describe.Lean(DescribeId.Create("four-factor-permutation-count"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor.permCount_eq"),
                H("Permutations between binary words"), StatementSource.FromAuthor(Disp(statement)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A permutation can carry one word to the other only when they have the same number of ones. At weight j, the ones and zeros can be matched independently, in j factorial times (4 minus j) factorial ways. The Lean proof checks every word pair over the four binary positions.")),
                    Paragraph(Text("Dividing the count by 24 gives the entry of the permutation average. Dividing by a further five gives the entry of the normalized fourth moment. In the trace of a product with a four-factor tensor, each term therefore pairs equal-weight words. The product of the four matrix entries can also be summed first against the weight of each outcome, giving the product of four ordinary trace pairings for that outcome."))),
                DescribeRole.Theorem))));
    }
}
