using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LatticeGauge.KleinGrid;

internal sealed class PinStructuresDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LatticeGauge/KleinGrid/PinStructures.";

    private static LibraryNoteRef KirbyTaylor => LibraryNoteRef.Create("D5/L/LatticeGauge/kirbytaylor1991pin");

    private static readonly Formula
        c = F.Id("c"), G = F.Id("G"), T = F.Id("T");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Representations on two-component spinors that cover the holonomy of the flat Klein bottle: for "
          + "each square of the lifted reflection there are exactly four.",
        H("Pin structures on the flat Klein bottle"),
        Blocks(
            Paragraph(Text("A field with two components, a spinor, has to be compared with itself when it is carried "
                + "around a closed path on a curved or glued surface. A pin structure fixes how this is "
                + "done. The Klein bottle is not orientable, so paths that reverse the orientation need a "
                + "lift of a reflection to spinors, and there are two conventions: the lift has the square "
                + "1 (type pin⁺) or −1 (type pin⁻).")),
            Paragraph(Text("On the flat Klein bottle the plane is glued by the translation t in the first direction "
                + "and by the glide reflection g, which reflects the first direction and moves along the "
                + "second one. These two maps satisfy t g t = g and generate the fundamental group. Fix two "
                + "anticommuting Hermitian 2 × 2 matrices with square 1, one for each direction. A pin "
                + "structure is then given by the matrices T and G by which spinors are multiplied under t "
                + "and g.")),
            Definition("clifford-pair", "IsCliffordPair", "Clifford pairs",
                Rows(
                    Seq(Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Fn("IsCliffordPair", Gam(D(1)), Gam(D(2))), Sp, Leftrightarrow, Sp, Gam(D(1)), Caret,
                        Grp(Star), Sp, Eq, Sp, Gam(D(1)), SemiSpace, Land, SemiSpace, Gam(D(2)), Caret,
                        Grp(Star), Sp, Eq, Sp, Gam(D(2))),
                    Seq(Quad, Sp, Land, SemiSpace, Gam(D(1)), Caret, Grp(D(2)), Sp, Eq, Sp, D(1), SemiSpace,
                        Land, SemiSpace, Gam(D(2)), Caret, Grp(D(2)), Sp, Eq, Sp, D(1), SemiSpace, Land,
                        SemiSpace, Gam(D(1)), Sp, Gam(D(2)), Sp, Eq, Sp, Minus, Sp, Gam(D(2)), Sp, Gam(D(1)))),
                Paragraph(Text("An example is given by the Pauli matrices diag(1,−1) and the matrix with rows (0,1) "
                    + "and (1,0)."))),
            Definition("klein-pin-structure", "IsPinStructure", "Pin structures as pairs of matrices",
                Rows(
                    Seq(Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Comma, T, Comma, G, Sp, InMacro, Sp, Mat,
                        Comma, SemiSpace, Every(Complexes, SigmaLower), Fn("IsPinStructure", Gam(D(1)),
                        Gam(D(2)), SigmaLower, T, G), Sp, Leftrightarrow),
                    Seq(Quad, Sp, T, Sp, Gam(D(1)), Sp, Eq, Sp, Gam(D(1)), Sp, T, SemiSpace, Land, SemiSpace,
                        T, Sp, Gam(D(2)), Sp, Eq, Sp, Gam(D(2)), Sp, T, SemiSpace, Land, SemiSpace, G, Sp,
                        Gam(D(1)), Sp, Eq, Sp, Minus, Sp, Gam(D(1)), Sp, G, SemiSpace, Land, SemiSpace, G, Sp,
                        Gam(D(2)), Sp, Eq, Sp, Gam(D(2)), Sp, G),
                    Seq(Quad, Sp, Land, SemiSpace, G, Caret, Grp(D(2)), Sp, Eq, Sp, SigmaLower, SemiSpace,
                        Land, SemiSpace, T, Sp, G, Sp, T, Sp, Eq, Sp, G)),
                Paragraph(Text("The first line says that T covers the identity, the holonomy of a translation, and "
                    + "that G covers the reflection of the first direction. The number σ is 1 for type pin⁺ "
                    + "and −1 for type pin⁻. The last equation is the relation of the fundamental group."))),
            Theorem("four-pin-structures", "pin_structures", "There are four structures of each type",
                Rows(
                    Seq(Forall, Sp, Gam(D(1)), Comma, Gam(D(2)), Sp, InMacro, Sp, Mat, Comma, SemiSpace,
                        Fn("IsCliffordPair", Gam(D(1)), Gam(D(2))), Sp, Rightarrow, Sp, Every(Complexes,
                        SigmaLower), SigmaLower, Sp, Neq, Sp, D(0), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Sp, Every(Mat, T, G), Fn("IsPinStructure", Gam(D(1)), Gam(D(2)),
                        SigmaLower, T, G), Sp, Leftrightarrow),
                    Seq(Quad, Quad, Sp, Exist(Complexes, Varepsilon, c), Open, Sp, Varepsilon, Sp, Eq, Sp,
                        D(1), Sp, Lor, Sp, Varepsilon, Sp, Eq, Sp, Minus, D(1), Sp, Close, SemiSpace, Land,
                        SemiSpace, c, Caret, Grp(D(2)), Sp, Eq, Sp, SigmaLower, SemiSpace, Land, SemiSpace, T,
                        Sp, Eq, Sp, Varepsilon, SemiSpace, Land, SemiSpace, G, Sp, Eq, Sp, c, Thin, Gam(D(2)),
                        Sp, Close),
                    Seq(Quad, Sp, Land, SemiSpace, Abs(Seq(OpenBrace, Sp, Open, T, Comma, G, Close, Sp, Mid,
                        Sp, Fn("IsPinStructure", Gam(D(1)), Gam(D(2)), SigmaLower, T, G), Sp, CloseBrace)), Sp,
                        Eq, Sp, D(4))),
                AssessedProvenance.FromLiterature(KirbyTaylor),
                Paragraph(Text("So the structures of type pin⁺ are given by the signs ε and c, and those of type "
                    + "pin⁻ by a sign ε and an imaginary unit c = ±i. A scalar stands for the corresponding "
                    + "multiple of the identity matrix.")),
                Paragraph(Text("A matrix that commutes with both matrices of the Clifford pair is a "
                    + "scalar. This applies to T and to the product of G with the second matrix of the "
                    + "pair. The remaining two equations reduce to ε² = 1 and c² = σ.")),
                Paragraph(Text("The hypothesis σ ≠ 0 is needed. For σ = 0 the equations G = c γ₂ and c² = "
                    + "0 give G = 0, and then T can be any multiple of the identity matrix, so there are "
                    + "infinitely many pairs.")),
                Paragraph(Text("The numbers agree with the topological classification. R. C. Kirby and L. R. Taylor "
                    + "describe pin⁻ structures on a surface by quadratic enhancements of the intersection "
                    + "form, of which the Klein bottle has four, and they mention its four pin⁺ structures. "
                    + "That the pairs (T,G) represent the topological pin structures is not part of the "
                    + "statement."))))));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula List(params Formula[] items) =>
        items.Aggregate((left, right) => Seq(left, Comma, Sp, right));

    private static Formula Every(Formula domain, params Formula[] variables) =>
        Seq(Forall, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Exist(Formula domain, params Formula[] variables) =>
        Seq(Exists, Sp, List(variables), Sp, InMacro, Sp, domain, Comma, SemiSpace);

    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));

    private static Formula Abs(Formula first) => Seq(Lvert, Sp, first, Sp, Rvert);

    private static Formula Mat => Seq(Complexes, Caret, Grp(D(2), Sp, Times, Sp, D(2)));

    private static Formula Gam(Formula first) => Sub(GammaLower, first);
}
