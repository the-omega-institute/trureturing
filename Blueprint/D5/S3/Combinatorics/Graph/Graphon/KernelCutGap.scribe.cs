using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonKernelCutGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Connectedness gives positive crossing mass for any fractional cut with nondegenerate mean.",
        H("An interval-kernel cut gap"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Write I for the unit interval and λ for its uniform measure. Connected(W) means positive cross integral on every measurable cut with two positive-measure sides. For a measurable f valued in I, F(W,f) is the integral of W(x,y) f(x)(1−f(y)) against the product λ law. The kernel is real-valued with all values in I.")),
            Describe.Lean(
                DescribeId.Create("graphon-kernelcutgap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/KernelCutGap.unitInterval_uniform_fractionalCut_gap"),
                H("An interval-kernel cut gap"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("W"), Sp, Colon, Sp, FormulaDsl.Id("I"), Caret, D(2), To, Sp, FormulaDsl.Id("I"), Comma, Sp, FormulaDsl.Id("Measurable"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, FormulaDsl.Id("Connected"), Open, FormulaDsl.Id("W"), Close, Comma, Sp, GammaLower, Sp, Gt, Sp, D(0)),
                Seq(Implies, Sp, Exists, Sp, Rho, Sp, Gt, Sp, D(0), Comma, Sp, Forall, Sp, FormulaDsl.Id("f"), Sp, Colon, Sp, FormulaDsl.Id("I"), To, Sp, FormulaDsl.Id("I"), Comma, Sp, FormulaDsl.Id("Measurable"), Open, FormulaDsl.Id("f"), Close, Sp, Implies, Comma),
                Seq(GammaLower, Sp, Le, Sp, FormulaDsl.Id("Mean"), Open, FormulaDsl.Id("f"), Close, Sp, Le, Sp, D(1), Minus, GammaLower, Sp, Implies, Sp, FormulaDsl.Id("F"), Open, FormulaDsl.Id("W"), Comma, FormulaDsl.Id("f"), Close, Sp, Ge, Sp, Rho, Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Connectedness gives positive crossing mass for any fractional cut with nondegenerate mean. Weak compactness and approximation by simple rectangle kernels make the positivity uniform on balanced fractional cuts."))),
                DescribeRole.Theorem)),
        []));
}
