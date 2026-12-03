using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class NormIncidenceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A degree-two field norm constructs maximal arcs and reduces disjointness of translated arcs to a trace condition.",
        H("Norm arcs and line incidence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normincidence-linepoints"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.linePoints"),
                H("Line Points"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    Forall, Sp, V("L"), InMacro, Sp, App(Named("Subspaces"), V("F"), Seq(V("E"), Times, Sp,
                    V("F"))), Comma, Sp, App(Named("linePoints"), V("L")), Eq, OpenBrace, V("p"), InMacro, Sp,
                    App(V("PG"), V("F"), Seq(V("E"), Times, Sp, V("F"))), Mid, Sp, App(Named("Subspace"),
                    V("p")), Subseteq, Sp, V("L"), CloseBrace))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("PG(F,V) is the set of one-dimensional subspaces of V over F. Subspace(p) is the one-dimensional subspace represented by p. Here V is E × F with its scalar action from the chosen F-algebra structure i."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normincidence-affinepoint"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.affinePoint"),
                H("Affine Point"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    Forall, Sp, V("x"), InMacro, Sp, V("E"), Comma, Sp, App(Named("affinePoint"), V("F"),
                    V("x")), Eq, OpenBracket, V("x"), Comma, Sp, D(1), CloseBracket, InMacro, Sp, App(V("PG"),
                    V("F"), Seq(V("E"), Times, Sp, V("F")))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Embed the extension in the chart with last homogeneous coordinate one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normincidence-norm-add-scalar"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.norm_add_scalar"),
                H("Norm add scalar"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("FiniteFields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    App(Named("finrank"), V("F"), V("E")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("u"), InMacro, Sp, V("E"), Comma, Sp, Forall, Sp, V("t"),
                    InMacro, Sp, V("F"), Comma, Sp, App(Named("Norm"), V("F"), V("E"), Seq(V("u"), Plus,
                    App(Named("algebraMap"), V("F"), V("E"), V("t")))), Eq, V("t"), Caret, Grp(D(2)), Plus,
                    App(Named("Trace"), V("F"), V("E"), V("u")), Cdot, Sp, V("t"), Plus, App(Named("Norm"),
                    V("F"), V("E"), V("u"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The algebra i fixes the scalar map, the norm and the relative trace. The identity uses rank two over the base field."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-mem-normconic-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.mem_normConic_iff"),
                H("Mem norm Conic iff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp, Forall, Sp, V("E"),
                    InMacro, Sp, Named("FiniteFields"), Comma, Sp, Forall, Sp, V("i"), InMacro, Sp,
                    App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp, App(Named("finrank"), V("F"),
                    V("E")), Eq, D(2), Sp, Rightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("a"), Comma, Sp,
                    V("s"), InMacro, Sp, V("F"), Comma, Sp, Forall, Sp, V("x"), InMacro, Sp, V("E"), Comma,
                    Sp, Parenthesized(Seq(V("x"), Comma, Sp, V("s"))), Neq, Sp, Parenthesized(Seq(D(0), Comma,
                    Sp, D(0))), Sp, Rightarrow, Sp, Parenthesized(Seq(OpenBracket, V("x"), Comma, Sp, V("s"),
                    CloseBracket, InMacro, Sp, App(Named("normConic"), V("E"), V("a")), Sp, Leftrightarrow,
                    Sp, App(Named("Norm"), V("F"), V("E"), V("x")), Eq, V("a"), Cdot, Sp, V("s"), Caret,
                    Grp(D(2))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The notation [x,s] denotes the ray of the nonzero vector (x,s) for the scalar action induced by i."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-projectivenormarc"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveNormArc"),
                H("Projective Norm Arc"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    Forall, Sp, V("c"), InMacro, Sp, V("E"), Comma, Sp, Forall, Sp, V("H"), InMacro, Sp,
                    App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("projectiveNormArc"), V("c"),
                    V("H")), Eq, OpenBrace, App(Named("affinePoint"), V("F"), Seq(V("c"), Plus, V("x"))), Mid,
                    Sp, V("x"), InMacro, Sp, V("E"), Sp, Land, Sp, App(Named("Norm"), V("F"), V("E"), V("x")),
                    InMacro, Sp, V("H"), CloseBrace))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Translate the affine image of the norm preimage of the subgroup."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normincidence-exists-trace-norm-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.exists_trace_norm_iff"),
                H("Exists trace norm iff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("FiniteCharTwoFields"),
                    Comma, Sp, Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")),
                    Comma, Sp, App(Named("finrank"), V("F"), V("E")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("t"), Comma, Sp, V("h"), InMacro, Sp, V("F"), Comma, Sp,
                    Parenthesized(Seq(Exists, Sp, V("x"), InMacro, Sp, V("E"), Comma, Sp, App(Named("Trace"),
                    V("F"), V("E"), V("x")), Eq, V("t"), Sp, Land, Sp, App(Named("Norm"), V("F"), V("E"),
                    V("x")), Eq, V("h"))), Sp, Leftrightarrow, Sp, Parenthesized(Seq(V("t"), Eq, D(0), Sp,
                    Lor, Sp, App(Named("absTrace"), V("F"), Seq(V("h"), Slash, V("t"), Caret, Grp(D(2)))),
                    Neq, Sp, D(0)))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The norm and trace use the indicated quadratic algebra structure i. The right-hand quotient uses field division, with the zero-trace case included separately."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-trace-zero-iff-scalar"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.trace_zero_iff_scalar"),
                H("Trace zero iff scalar"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("E"), InMacro, Sp, Named("FiniteFields"), Comma, Sp, Forall, Sp, V("i"), InMacro, Sp,
                    App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp, App(Named("finrank"), V("F"),
                    V("E")), Eq, D(2), Sp, Rightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("x"), InMacro, Sp,
                    V("E"), Comma, Sp, Parenthesized(Seq(App(Named("Trace"), V("F"), V("E"), V("x")), Eq,
                    D(0), Sp, Leftrightarrow, Sp, Parenthesized(Seq(Exists, Sp, V("t"), InMacro, Sp, V("F"),
                    Comma, Sp, V("x"), Eq, App(Named("algebraMap"), V("F"), V("E"), V("t"))))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the specified algebra structure i, the trace-zero elements are the image of its scalar map."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-card-projectivenormarc"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.card_projectiveNormArc"),
                H("Card projective Norm Arc"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("FiniteFields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    App(Named("finrank"), V("F"), V("E")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("c"), InMacro, Sp, V("E"), Comma, Sp, Forall, Sp, V("H"),
                    InMacro, Sp, App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("natCard"), V("H")),
                    Eq, D(4), Sp, Rightarrow, Sp, App(Named("ncard"), App(Named("projectiveNormArc"), V("c"),
                    V("H"))), Eq, D(3), Cdot, Sp, App(Named("natCard"), V("F")), Plus, D(4)))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("natCard is Lean’s natural cardinality of a type, and ncard is the corresponding cardinality of a set. The finite hypotheses make these ordinary finite cardinalities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-projectiveline-card-inter"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveLine_card_inter"),
                H("Projective Line card inter"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("FiniteCharTwoFields"),
                    Comma, Sp, Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")),
                    Comma, Sp, App(Named("finrank"), V("F"), V("E")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("c"), InMacro, Sp, V("E"), Comma, Sp, Forall, Sp, V("H"),
                    InMacro, Sp, App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("natCard"), V("H")),
                    Eq, D(4), Sp, Rightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("L"), InMacro, Sp,
                    App(Named("Subspaces"), V("F"), Seq(V("E"), Times, Sp, V("F"))), Comma, Sp,
                    App(Named("finrank"), V("F"), V("L")), Eq, D(2), Sp, Rightarrow, Sp, App(Named("ncard"),
                    App(Named("inter"), App(Named("projectiveNormArc"), V("c"), V("H")),
                    App(Named("linePoints"), V("L")))), InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(4),
                    CloseBrace))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Affine lines meet the norm levels in zero or four points in total. The line at infinity is external."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-artinschreier-iff-trace-zero"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.artinSchreier_iff_trace_zero"),
                H("Artin Schreier iff trace zero"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("c"), InMacro, Sp, V("F"), Comma, Sp, Parenthesized(Seq(Exists, Sp, V("x"), InMacro, Sp,
                    V("F"), Comma, Sp, V("x"), Caret, Grp(D(2)), Plus, V("x"), Eq, V("c"))), Sp,
                    Leftrightarrow, Sp, App(Named("absTrace"), V("F"), V("c")), Eq, D(0)))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The map x ↦ x²+x has kernel of order two. Its image is the kernel of the absolute trace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-disjoint-projectivenormarcs-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.disjoint_projectiveNormArcs_iff"),
                H("Disjoint projective Norm Arcs iff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("FiniteCharTwoFields"),
                    Comma, Sp, Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")),
                    Comma, Sp, App(Named("finrank"), V("F"), V("E")), Eq, D(2), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("H"), Comma, Sp, V("K"), InMacro, Sp,
                    App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("Disjoint"),
                    App(Named("projectiveNormArc"), D(0), V("H")), App(Named("projectiveNormArc"), D(1),
                    V("K"))), Sp, Leftrightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("h"), InMacro, Sp,
                    V("H"), Comma, Sp, Forall, Sp, V("k"), InMacro, Sp, V("K"), Comma, Sp, V("h"), Plus,
                    V("k"), Neq, Sp, D(1), Sp, Land, Sp, App(Named("absTrace"), V("F"), Seq(V("h"), Slash,
                    Parenthesized(Seq(D(1), Plus, V("h"), Plus, V("k"))), Caret, Grp(D(2)))), Eq, D(0)))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A common point forces a relative trace determined by its two norms. The resulting trace-norm equation decides when an intersection exists."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normincidence-abstrace"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.absTrace"),
                H("Abs Trace"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp,
                    App(Named("absTrace"), V("F")), InMacro, Sp, App(Named("LinearMaps"), App(V("GF"), D(2)),
                    V("F"), App(V("GF"), D(2))), Sp, Land, Sp, Parenthesized(Seq(Forall, Sp, V("x"), InMacro,
                    Sp, V("F"), Comma, Sp, App(Named("absTrace"), V("F"), V("x")), Eq, App(Named("Trace"),
                    App(V("GF"), D(2)), V("F"), V("x"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The absolute trace takes values in the prime field of order two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normincidence-normconic"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.normConic"),
                H("Norm Conic"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("E"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    Forall, Sp, V("i"), InMacro, Sp, App(Named("FieldAlgebras"), V("F"), V("E")), Comma, Sp,
                    Forall, Sp, V("a"), InMacro, Sp, V("F"), Comma, Sp, App(Named("normConic"), V("E"),
                    V("a")), Eq, OpenBrace, App(Named("affinePoint"), V("F"), V("x")), Mid, Sp, V("x"),
                    InMacro, Sp, V("E"), Sp, Land, Sp, App(Named("Norm"), V("F"), V("E"), V("x")), Eq, V("a"),
                    CloseBrace))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A norm level homogenizes by the square of the last coordinate."))),
                DescribeRole.Definition))));
    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
