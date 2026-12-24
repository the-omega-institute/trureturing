using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonIntermediateCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "After integrating out the outside types, the outside-neighbor count has a binomial law.",
        H("Intermediate connected cut sides"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let ν be a probability measure on a measurable type space and W a measurable unit-interval kernel. Define g by the closed integral-degree sublevel sets and let L be the Laplace transform of the integral degree. The finite sum runs over the selected sizes S. The bound applies to its displayed majorant of the intermediate cut contributions.")),
            Describe.Lean(
                DescribeId.Create("graphon-intermediatecuts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts.intermediate_cut_geometric_sum_bound"),
                H("Intermediate connected cut sides"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("g"), Open, FormulaDsl.Id("t"), Close, Eq, FormulaDsl.Id("o"), Open, FormulaDsl.Id("t"), Close, Sp, Open, FormulaDsl.Id("t"), To, D(0), Caret, Grp(Plus), Close, Sp, Implies, Sp, Exists, Sp, GammaLower, Sp, InMacro, Sp, Open, D(0), Comma, D(1), Slash, D(2), CloseBracket, Comma),
                Seq(Forall, Sp, FormulaDsl.Id("n"), Comma, FormulaDsl.Id("r"), Comma, FormulaDsl.Id("m"), Sp, InMacro, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Comma, Sp, Forall, Sp, FormulaDsl.Id("S"), Sp, Subseteq, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Sp, FormulaDsl.Id("finite"), Comma, Sp, Open, Forall, Sp, FormulaDsl.Id("j"), Sp, InMacro, Sp, FormulaDsl.Id("S"), Comma, Sp, D(0), Sp, Lt, Sp, FormulaDsl.Id("j"), Sp, Land, Sp, FormulaDsl.Id("m"), Sp, Le, Sp, FormulaDsl.Id("j"), Sp, Land, Sp, FormulaDsl.Id("j"), Sp, Le, Sp, GammaLower, Sp, FormulaDsl.Id("n"), Close),
                Seq(Implies, Sp, Sum, Underscore, Grp(FormulaDsl.Id("j"), Sp, InMacro, Sp, FormulaDsl.Id("S")), Sp, D(2), Caret, FormulaDsl.Id("r"), Sp, FormulaDsl.Id("C"), Open, FormulaDsl.Id("n"), Comma, FormulaDsl.Id("j"), Close, Sp, FormulaDsl.Id("L"), Open, FormulaDsl.Id("n"), Slash, Open, D(8), FormulaDsl.Id("j"), Close, Close, Caret, FormulaDsl.Id("j"), Sp, Le, Sp, D(2), Caret, FormulaDsl.Id("r"), Sp, Open, D(1), Slash, D(2), Close, Caret, FormulaDsl.Id("m"), Slash, Open, D(1), Minus, D(1), Slash, D(2), Close, Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("After integrating out the outside types, the outside-neighbor count has a binomial law. Combining its lower-tail moment estimate with the degree Laplace bound yields a geometric majorant over intermediate side sizes."))),
                DescribeRole.Theorem)),
        []));
}
