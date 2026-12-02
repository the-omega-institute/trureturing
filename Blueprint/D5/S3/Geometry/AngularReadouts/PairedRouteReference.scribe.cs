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
            H("Common blind directions and compatible observations"),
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
                Amp, D(0), Lt, F.Id("B"), Sp, Rightarrow, Sp, Open, F.Id("M"), Open, F.Id("z"), Close, Eq, F.Id("M"), Open, F.Id("w"), Close, Sp, Leftrightarrow, Sp,
                F.Id("z"), Eq, F.Id("w"), Sp, Lor, Sp, F.Id("z"), Eq, Minus, F.Id("w"), Sp, Lor, Sp,
                F.Id("z"), Caret, D(2), Plus, F.Id("w"), Caret, D(2), Eq, D(1,2), F.Id("B"), Close,
                End, Grp(F.Id("aligned"))))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("In dimension d, take any n labeled pairs of vectors aᵢ,bᵢ and a common unit reference h. Both routes give the same signed overlap at every address exactly when h is orthogonal to W. A proper subspace has a nonzero orthogonal vector, which can be normalized. Fewer than d vectors span a proper subspace. The resulting common reference also gives equal readings after applying any scalar function at each address.")),
                Paragraph(Text("For arbitrary two labeled response vectors x,y, a single reported vector can lie within the coordinatewise error tolerances eᵢ of both exactly under the displayed inequalities. Necessity follows by the triangle inequality, and the componentwise midpoints give a report attaining the bound.")),
                Paragraph(Text("At dimension zero no unit reference exists and the difference span is the whole zero space. The span equivalence specializes directly. The signed-reading clause quantifies over the available unit references.")),
                Paragraph(Text("For positive squared scale B the signed overlap z is in homogeneous coordinates. Dividing by 4√B gives the normalized signed overlap. Its square is X=z²/(16B), and M(z)=8(1+3X−4X²)/15. Then M(z)−M(w) factors as (z−w)(z+w)(12B−z²−w²)/(120B²), which gives the three alternatives in the last equivalence."))),
            DescribeRole.Theorem),
            Paragraph(Text("Worked example. The two scalar-first homogeneous waist-route quaternions are (745,144,0,0) and (756,65,0,0), both of squared norm 575761. Generate the eight gate numerators (1,±1,±1,±1) in lexicographic sign order with plus first. The right gate index occupies the low three bits of the address. For A=(1,1,1,1), B=(1,1,1,−1) and C=(1,1,−1,1), the addresses 0,1,2,8 select (A,A),(A,B),(A,C),(B,A). At each address take the Hamilton product L q conjugate(R) for both raw routes.")),
            Paragraph(Text("Each resulting vector has squared norm 16·575761. The four left-minus-right rows in the stated order have determinant −4374612992. The general span criterion therefore excludes a common signed blind direction. Any three addresses do admit one. With separately fitted references h₀=(1,0,0,0) and h₁=(180,0,−19,0)/181, both pilots have unit norm, their directions differ up to sign, and the four signed readings on either route are 2980,1778,1202,1202. Any scalar postprocessing agrees on those pairs. The standard-library Python example in the PR verifies every value from the raw inputs. https://github.com/the-omega-institute/trureturing/pull/38196")),
            Paragraph(Text("For the mixed meter take the squared scale 575761. A positive separation margin for the same four addresses with a shared reference needs the nonlinear collision analysis. The book experiment supplies executable rational chart bounds and an upper witness. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336103764")),
            Paragraph(Text("For separately fitted references and this mixed meter, the linked book certificate reduces all 906192 six-address subsets of the 32 distinct unsigned address pairs to 14848 symmetry orbits, finding a collision for each representative. Its separate seven-address calculation proves sufficiency of 4,11,15,17,24,27,28 in the same convention. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7336469736")))));
}
