using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonDegreeFirstMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conditional on the type of one vertex, its incident statuses give an exact binomial degree distribution.",
        H("Graphon first moment for low-degree vertices"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let μ be a probability measure on a measurable type space and let W be a measurable symmetric kernel with values in the unit interval. The function g is the μ-mass of the types with integral degree at most t. Expectation is over independent μ-types and the fixed-type pair-status law at cut q on n+1 vertices. The count N includes vertices of degree at most the fixed natural threshold r.")),
            Describe.Lean(
                DescribeId.Create("graphon-degreefirstmoment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment.tendsto_averagedLowMean"),
                H("Graphon first moment for low-degree vertices"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(D(0), Sp, Lt, Sp, FormulaDsl.Id("q"), Sp, Le, Sp, D(1), Comma, Sp, FormulaDsl.Id("g"), Open, FormulaDsl.Id("t"), Close, Eq, FormulaDsl.Id("o"), Open, FormulaDsl.Id("t"), Close, Sp, Open, FormulaDsl.Id("t"), To, D(0), Caret, Grp(Plus), Close, Comma, Sp, FormulaDsl.Id("r"), Sp, InMacro, Sp, Seq(Mathbb, Grp(FormulaDsl.Id("N")))),
                Seq(Implies, Sp, Lim, Underscore, Grp(FormulaDsl.Id("n"), To, Infty), Sp, FormulaDsl.Id("E"), OpenBracket, FormulaDsl.Id("N"), Underscore, FormulaDsl.Id("r"), Open, FormulaDsl.Id("n"), Plus, D(1), Comma, FormulaDsl.Id("q"), Close, CloseBracket, Eq, D(0), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Conditional on the type of one vertex, its incident statuses give an exact binomial degree distribution. Bounding the binomial lower tail by the degree Laplace envelope yields decay of the expected low-degree count."))),
                DescribeRole.Theorem)),
        []));
}
