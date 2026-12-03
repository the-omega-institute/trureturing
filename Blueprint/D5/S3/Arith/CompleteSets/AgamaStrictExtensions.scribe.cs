using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CompleteSets;

internal sealed class AgamaStrictExtensionsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CompleteSets/AgamaStrictExtensions";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every number of additions at least two is possible, and a single addition is possible exactly outside the singletons {1} and {2}.",
        H("Exact sizes of strict complete extensions"),
        Blocks(
            Describe.Lean(DescribeId.Create("agama-strict-complete-extension-iff"),
                DeclarationHandle.Create(Gid + ".exists_strict_complete_extension_iff"),
                H("Which numbers of added elements are possible"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let T be any finite set of positive integers, including the empty "
                        + "set. A strict complete extension is a finite positive set U properly containing "
                        + "T whose sum divides its product. Write E(T, n) for the existence of such a U "
                        + "with exactly n new elements.")),
                    Paragraph(Text("If P and S are the product and sum of T and P is at least 3, "
                        + "adjoin (P−1)S. It is larger than S, hence fresh, and the resulting sum PS "
                        + "divides the resulting product (P−1)PS. Adjoining the current sum plus 3 "
                        + "as a preliminary step gives a fresh positive element and raises the product "
                        + "to at least 3. Repeating this step before the final completion gives "
                        + "any prescribed number of additions from 2 onward. The completing point "
                        + "specializes Dave Benson's formula x = mS/(P−m) at m = P−1. "
                        + "[Benson's MathOverflow answer](https://mathoverflow.net/a/495578)")),
                    Paragraph(Text("For a single addition, the low-product inputs are the subsets of "
                        + "{1, 2}. The empty set extends to {1}, and {1, 2} extends to {1, 2, 3}. "
                        + "A fresh positive a cannot complete {1}, because a+1 exceeds the positive "
                        + "product a. For {2}, the ratio 2a/(a+2) lies strictly between 0 and 2. "
                        + "The only possible integer ratio is 1, which requires the already present a=2. "
                        + "Thus the minimum is two for these singletons and one for every other input.")),
                    Paragraph(Text("Agama's Corollary 1 already gives a complete positive odd initial "
                        + "interval containing any finite positive input, which settles unrestricted "
                        + "existence in Conjecture 3.2. "
                        + "[Agama, Complete sets, arXiv v2, Corollary 1 and Conjecture 3.2](https://arxiv.org/pdf/1802.05124v2#page=5)"))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var t = F.Id("T");
        var n = F.Id("n");
        var one = new Formula.SetLiteral([D(1)]);
        var two = new Formula.SetLiteral([D(2)]);
        return Seq(Call("E", t, n), Sp, Iff, Sp, D(2), Sp, Le, Sp, n, Sp, Lor, Sp,
            Open, Equal(n, D(1)), Sp, Land, Sp, t, Sp, Neq, Sp, one, Sp, Land, Sp,
            t, Sp, Neq, Sp, two, Close);
    }
}
