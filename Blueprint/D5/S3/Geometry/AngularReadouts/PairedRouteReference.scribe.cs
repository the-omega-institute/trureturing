using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class PairedRouteReferenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two route signals share a reference direction at every labeled address. How many addresses can force their signed overlaps to differ, and what happens if each route can fit its own reference?",
        H("Common and separately fitted references"),
        Blocks(Describe.Lean(DescribeId.Create("blind-reference-law"),
            DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/PairedRouteReference.blind_reference_law"),
            H("Common blind directions and an exact four-address refit"),
            StatementSource.FromAuthor(Disp(Seq(Begin, Grp(F.Id("aligned")),
                Amp, F.Id("W"), Eq, Operatorname, Grp(F.Id("span")), OpenBrace, Sp, F.Id("a"), Underscore, F.Id("i"), Minus,
                F.Id("b"), Underscore, F.Id("i"), CloseBrace, Comma, RowBreak,
                Amp, Open, Exists, Sp, F.Id("h"), Comma, Sp, Vert, Sp, F.Id("h"), Vert, Eq, D(1), Comma, Sp,
                Forall, Sp, F.Id("i"), Comma, Sp, Langle, Sp, F.Id("a"), Underscore, F.Id("i"), Comma, F.Id("h"), Rangle, Eq,
                Langle, Sp, F.Id("b"), Underscore, F.Id("i"), Comma, F.Id("h"), Rangle, Close, Sp,
                Leftrightarrow, Sp, F.Id("W"), Neq, Sp, Mathbb, Grp(F.Id("R")), Caret, F.Id("d"), Comma, RowBreak,
                Amp, F.Id("n"), Lt, F.Id("d"), Sp, Rightarrow, Sp, F.Id("W"), Neq, Sp, Mathbb, Grp(F.Id("R")), Caret, F.Id("d"), Comma, RowBreak,
                Amp, Open, Exists, Sp, F.Id("r"), Comma, Sp, Forall, Sp, F.Id("i"), Comma, Sp, Max, Open, Lvert, Sp,
                F.Id("r"), Underscore, F.Id("i"), Minus, F.Id("x"), Underscore, F.Id("i"), Rvert, Comma, Lvert, Sp,
                F.Id("r"), Underscore, F.Id("i"), Minus, F.Id("y"), Underscore, F.Id("i"), Rvert, Close, Leq, Sp, F.Id("e"), Underscore, F.Id("i"), Close, RowBreak,
                Amp, Quad, Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("i"), Comma, Sp, Lvert, Sp, F.Id("x"), Underscore, F.Id("i"), Minus,
                F.Id("y"), Underscore, F.Id("i"), Rvert, Leq, D(2), F.Id("e"), Underscore, F.Id("i"), Comma, RowBreak,
                Amp, F.Id("W"), Underscore, Grp(Mathrm, Grp(F.Id("waist"))), Eq, Mathbb, Grp(F.Id("R")), Caret, D(4), Comma, Quad, Sp,
                F.Id("h"), Underscore, D(0), Eq, Open, D(1), Comma, D(0), Comma, D(0), Comma, D(0), Close, Comma, Quad, Sp,
                F.Id("h"), Underscore, D(1), Eq, Frac, Grp(Open, D(1,8,0), Comma, D(0), Comma, Minus, D(1,9), Comma, D(0), Close), Grp(D(1,8,1)), Comma, RowBreak,
                Amp, Forall, Sp, F.Id("i"), InMacro, Sp, OpenBrace, D(0), Comma, D(1), Comma, D(2), Comma, D(8), CloseBrace,
                Comma, Quad, Sp, Langle, Sp, F.Id("a"), Underscore, F.Id("i"), Comma, F.Id("h"), Underscore, D(0), Rangle, Eq,
                Langle, Sp, F.Id("b"), Underscore, F.Id("i"), Comma, F.Id("h"), Underscore, D(1), Rangle, Comma, RowBreak,
                Amp, F.Id("M"), Open, F.Id("z"), Close, Eq, F.Id("M"), Open, F.Id("w"), Close, Sp, Leftrightarrow, Sp,
                F.Id("z"), Eq, F.Id("w"), Sp, Lor, Sp, F.Id("z"), Eq, Minus, F.Id("w"), Sp, Lor, Sp,
                F.Id("z"), Caret, D(2), Plus, F.Id("w"), Caret, D(2), Eq, D(1,2), Cdot, D(5,7,5,7,6,1),
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("In dimension d, take any n labeled pairs of vectors aᵢ,bᵢ and a common unit reference h. Both routes give the same signed overlap at every address exactly when h is orthogonal to W. A proper subspace has a nonzero orthogonal vector, which can be normalized. Fewer than d vectors span a proper subspace. The resulting common reference also gives equal readings after applying any scalar function at each address.")),
                Paragraph(Text("For arbitrary two labeled response vectors x,y, a single reported vector can lie within the coordinatewise error tolerances eᵢ of both exactly under the displayed inequalities. Necessity follows by the triangle inequality, and the componentwise midpoints give a report attaining the bound.")),
                Paragraph(Text("For the waist experiment, the scalar-first homogeneous route quaternions are (745,144,0,0) and (756,65,0,0). Each has squared norm 575761. The address packs the right trigram into the low three bits, with zero denoting plus in scalar-first coordinate order. In address order 0,1,2,8, the left and right unit gate numerators are selected from A=(1,1,1,1), B=(1,1,1,−1) and C=(1,1,−1,1). The four pairs are (A,A),(A,B),(A,C),(B,A). Form each route vector by the Hamilton product L q conjugate(R). Their homogeneous squared norm is 16·575761. The four difference vectors span real four-space: their four homogeneous overlap equations force all reference coordinates to zero. Every three-address choice, including choices from the other native gates, admits a common signed blind reference by the dimension bound.")),
                Paragraph(Text("Separate unit references h₀,h₁ produce the same signed readings at all four labels. Their first coordinates differ even after either sign choice. Every scalar postprocessing therefore agrees in this separately fitted experiment. For the specified mixed meter set X=z²/(16·575761) and M(z)=8(1+3X−4X²)/15. Factoring M(z)−M(w) gives the three displayed possibilities for a collision. For a common reference these extra equalities matter whenever only the mixed-meter values are available.")),
                Paragraph(Text("At dimension zero no unit reference exists and the difference span is the whole zero space. The design-wide equivalence specializes directly, since only the observed readings quantify over an existing unit reference. The linked book comment gives the numerical common-reference separation bound for this nonlinear meter. Its separate rational certificate verifies the four coordinate charts and the upper witness. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336103764")),
                Paragraph(Text("For these two routes and this mixed meter, a subsequent computational certificate in the book finds that seven fixed labeled native addresses are necessary and sufficient when each route fits its own reference. In the same plus-first address convention, one sufficient set is 4,11,15,17,24,27,28. The certificate covers all six-address choices. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336469736"))),
            DescribeRole.Theorem))));
}
