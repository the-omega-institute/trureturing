using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.HegerNagy;

internal sealed class ProjectiveConstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Translation and projectivity give two constructions of disjoint maximal arcs in the projective plane over a finite field.",
        H("Projective construction of disjoint arcs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-coordinatenorm"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.coordinateNorm"),
                H("Coordinate Norm"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp, Forall, Sp, DeltaLower,
                    Comma, Sp, V("x"), Comma, Sp, V("y"), InMacro, Sp, V("F"), Comma, Sp,
                    App(Named("coordinateNorm"), DeltaLower, V("x"), V("y")), Eq, V("x"), Caret, Grp(D(2)),
                    Plus, V("x"), Cdot, Sp, V("y"), Plus, DeltaLower, Cdot, Sp, V("y"), Caret, Grp(D(2))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The element represented by (x,y) in a quadratic basis with relative trace one and norm δ has this norm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-ismaximalfourarc"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.IsMaximalFourArc"),
                H("Is Maximal Four Arc"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp, Forall, Sp, V("V"),
                    InMacro, Sp, App(Named("VectorSpaces"), V("F")), Comma, Sp, Forall, Sp, V("S"), Subseteq,
                    Sp, App(V("PG"), V("F"), V("V")), Comma, Sp, App(Named("IsMaximalFourArc"), V("S")), Sp,
                    Leftrightarrow, Sp, Parenthesized(Seq(App(Named("ncard"), V("S")), Eq, D(3), Cdot, Sp,
                    App(Named("natCard"), V("F")), Plus, D(4), Sp, Land, Sp, Parenthesized(Seq(Forall, Sp,
                    V("L"), InMacro, Sp, App(Named("Subspaces"), V("F"), V("V")), Comma, Sp,
                    App(Named("finrank"), V("F"), V("L")), Eq, D(2), Sp, Rightarrow, Sp, App(Named("ncard"),
                    App(Named("inter"), V("S"), App(V("PG"), V("F"), V("L")))), InMacro, Sp, OpenBrace, D(0),
                    Comma, Sp, D(4), CloseBrace))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("V is an additive commutative group with an F-module structure. PG(F,V) consists of its one-dimensional subspaces, and PG(F,L) denotes the points represented by subspaces of L, viewed in PG(F,V). natCard and ncard are Lean’s natural cardinalities of types and sets, respectively, with value zero on infinite types and sets."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-hasdisjointfourarcs"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.HasDisjointFourArcs"),
                H("Has Disjoint Four Arcs"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    App(Named("HasDisjointFourArcs"), V("F")), Sp, Leftrightarrow, Sp,
                    Parenthesized(Seq(Exists, Sp, V("A"), Comma, Sp, V("B"), Subseteq, Sp, App(V("PG"),
                    V("F"), Seq(V("F"), Caret, Grp(D(3)))), Comma, Sp, App(Named("IsMaximalFourArc"), V("A")),
                    Sp, Land, Sp, App(Named("IsMaximalFourArc"), V("B")), Sp, Land, Sp, App(Named("Disjoint"),
                    V("A"), V("B"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here F³ is the space of triples over F. IsMaximalFourArc uses natural cardinalities and tests every rank-two subspace of this space."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-translationcertificate"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.TranslationCertificate"),
                H("Translation Certificate"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("CharTwoFields"), Comma, Sp, Forall, Sp,
                    V("H"), Comma, Sp, V("K"), InMacro, Sp, App(Named("AddSubgroups"), V("F")), Comma, Sp,
                    App(Named("TranslationCertificate"), V("H"), V("K")), Sp, Leftrightarrow, Sp,
                    Parenthesized(Seq(Forall, Sp, V("h"), InMacro, Sp, V("H"), Comma, Sp, Forall, Sp, V("k"),
                    InMacro, Sp, V("K"), Comma, Sp, V("h"), Plus, V("k"), Neq, Sp, D(1), Sp, Land, Sp,
                    App(Named("absTrace"), V("F"), Seq(V("h"), Slash, Parenthesized(Seq(D(1), Plus, V("h"),
                    Plus, V("k"))), Caret, Grp(D(2)))), Eq, D(0)))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every pair of subgroup values has a nonzero relative trace candidate and satisfies the indicated absolute-trace equation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-projectivitycertificate"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.ProjectivityCertificate"),
                H("Projectivity Certificate"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("Fields"), Comma, Sp, Forall, Sp, DeltaLower,
                    InMacro, Sp, V("F"), Comma, Sp, Forall, Sp, V("H"), InMacro, Sp,
                    App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("ProjectivityCertificate"),
                    DeltaLower, V("H")), Sp, Leftrightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("x"), Comma,
                    Sp, V("y"), InMacro, Sp, V("F"), Comma, Sp, App(Named("coordinateNorm"), DeltaLower,
                    V("x"), V("y")), InMacro, Sp, V("H"), Sp, Rightarrow, Sp, V("y"), Plus, D(1), Neq, Sp,
                    D(0), Sp, Rightarrow, Sp, Forall, Sp, V("h"), InMacro, Sp, V("H"), Comma, Sp,
                    App(Named("coordinateNorm"), DeltaLower, Seq(V("x"), Plus, D(1)), V("y")), Neq, Sp,
                    V("h"), Cdot, Sp, Parenthesized(Seq(V("y"), Plus, D(1))), Caret, Grp(D(2))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an affine point of the first arc whose image is affine, the second norm equation must fail for every subgroup element."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-hasdisjointfourarcs-of-translation"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_translation"),
                H("Has Disjoint Four Arcs of translation"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    V("H"), Comma, Sp, V("K"), InMacro, Sp, App(Named("AddSubgroups"), V("F")), Comma, Sp,
                    App(Named("natCard"), V("H")), Eq, D(4), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(App(Named("natCard"), V("K")), Eq, D(4), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(App(Named("TranslationCertificate"), V("H"), V("K")), Sp, Rightarrow,
                    Sp, App(Named("HasDisjointFourArcs"), V("F"))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoin a root of a quadratic with trace-one constant and apply the translation certificate in its affine chart."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-hasdisjointfourarcs-of-projectivity"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_projectivity"),
                H("Has Disjoint Four Arcs of projectivity"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), InMacro, Sp, Named("FiniteCharTwoFields"), Comma, Sp, Forall, Sp,
                    DeltaLower, InMacro, Sp, V("F"), Comma, Sp, App(Named("absTrace"), V("F"), DeltaLower),
                    Eq, D(1), Sp, Rightarrow, Sp, Parenthesized(Seq(Forall, Sp, V("H"), InMacro, Sp,
                    App(Named("AddSubgroups"), V("F")), Comma, Sp, App(Named("natCard"), V("H")), Eq, D(4),
                    Sp, Rightarrow, Sp, Parenthesized(Seq(App(Named("ProjectivityCertificate"), DeltaLower,
                    V("H")), Sp, Rightarrow, Sp, App(Named("HasDisjointFourArcs"), V("F"))))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the projectivity [x:y:z] ↦ [x+z:y:y+z]. Points that map to infinity cannot lie in the original arc."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("projectiveconstruction-of-ringequiv"),
                DeclarationHandle.Create("D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.of_ringEquiv"),
                H("Of ring Equiv"),
                StatementSource.FromAuthor(Disp(
                    Seq(Forall, Sp, V("F"), Comma, Sp, V("G"), InMacro, Sp, Named("Fields"), Comma, Sp,
                    App(Named("HasDisjointFourArcs"), V("F")), Sp, Rightarrow, Sp,
                    Parenthesized(Seq(Parenthesized(Seq(Exists, Sp, V("r"), InMacro, Sp,
                    App(Named("RingEquiv"), V("F"), V("G")), Comma, Sp, Named("True"))), Sp, Rightarrow, Sp,
                    App(Named("HasDisjointFourArcs"), V("G"))))))),
                
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each field isomorphism r from F to G, the coordinatewise map on triples gives a bijection of projective points and transports the line counts."))),
                DescribeRole.Theorem))));
    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
}
