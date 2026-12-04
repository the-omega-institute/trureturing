using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.BinaryHyperplaneSections;

internal sealed class BinarySectionSectionGeometryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/kurz2026alphapoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary hyperplane sections and their incidences.",
        H("Binary hyperplane sections and their incidences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sectiongeometry-dim"), DeclarationHandle.Create(Prefix + "dim"),
                H("Dim"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The dimension of a subspace is its vector dimension over the binary field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-points"), DeclarationHandle.Create(Prefix + "points"),
                H("Points"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The projective points of a subspace are its nonzero vectors, each of which represents a unique one-dimensional subspace."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-points"), DeclarationHandle.Create(Prefix + "card_points"),
                H("Card points"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A binary vector space of dimension d has 2 to the power d minus one projective points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-points-mono"), DeclarationHandle.Create(Prefix + "points_mono"),
                H("Points mono"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Containment of subspaces implies containment of their point sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-points-inf"), DeclarationHandle.Create(Prefix + "points_inf"),
                H("Points inf"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The points of an intersection are the intersection of the corresponding point sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-is-line-points"), DeclarationHandle.Create(Prefix + "isLine_points"),
                H("Is line points"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The nonzero vectors of a two-dimensional binary subspace form a projective line."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-section"), DeclarationHandle.Create(Prefix + "Section"),
                H("Section"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A section consists of three-dimensional blocks, with pairwise intersection dimension at most one and exactly five blocks through each nonzero vector. The ambient dimension is specified where the section is used."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-inner"), DeclarationHandle.Create(Prefix + "inner"),
                H("Inner"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inner blocks of a subspace are the blocks it contains."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-outer"), DeclarationHandle.Create(Prefix + "outer"),
                H("Outer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The outer blocks of a subspace are the blocks it does not contain."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-focus"), DeclarationHandle.Create(Prefix + "Focus"),
                H("Focus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A focus is a nonzero point of a five-dimensional subspace that lies in every inner block."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-foci"), DeclarationHandle.Create(Prefix + "foci"),
                H("Foci"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The focal points are the vectors that are a focus of some five-dimensional subspace."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-nonfocal"), DeclarationHandle.Create(Prefix + "nonfocal"),
                H("Nonfocal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The nonfocal points are the nonzero vectors outside the set of foci."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-bound42"), DeclarationHandle.Create(Prefix + "Bound42"),
                H("Bound42"), StatementSource.FromAuthor(Disp(BoundStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a binary ambient space of dimension six, every section has at least 42 nonfocal points."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-point-block-inf"), DeclarationHandle.Create(Prefix + "card_point_block_inf"),
                H("Card point block inf"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Distinct blocks have at most one common projective point."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-inf-dim-outer"), DeclarationHandle.Create(Prefix + "inf_dim_outer"),
                H("Inf dim outer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An outer block cuts a five-dimensional subspace in a two-dimensional subspace of a six-dimensional section."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-blocks"), DeclarationHandle.Create(Prefix + "card_blocks"),
                H("Card blocks"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A six-dimensional section has 45 blocks by double counting incidences with points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-inner-outer"), DeclarationHandle.Create(Prefix + "card_inner_outer"),
                H("Card inner outer"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A five-dimensional subspace of a six-dimensional section has five inner blocks and 40 outer blocks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-focus-blocks-inner"), DeclarationHandle.Create(Prefix + "focus_blocks_inner"),
                H("Focus blocks inner"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inner blocks of a beta-flat are precisely the five blocks through its focus."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-focus-inner-cover"), DeclarationHandle.Create(Prefix + "focus_inner_cover"),
                H("Focus inner cover"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The inner blocks of a beta-flat cover its points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-traces"), DeclarationHandle.Create(Prefix + "traces"),
                H("Traces"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual trace family consists of the point sets of the intersections of outer blocks with the flat."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-traces-avoid-focus"), DeclarationHandle.Create(Prefix + "traces_avoid_focus"),
                H("Traces avoid focus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual traces of the outer blocks avoid the focus of a beta-flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-flat-count-impossible"), DeclarationHandle.Create(Prefix + "flat_count_impossible"),
                H("Flat count impossible"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If every exterior point misses at least two radical pairs and each of at most four wholly nonfocal pairs is missed by at most eight exterior points, the two incidence counts contradict one another over 32 exterior points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-eligible-lines"), DeclarationHandle.Create(Prefix + "eligibleLines"),
                H("Eligible lines"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The geometrically eligible traces are the lines in the flat avoiding the focus that do not lie in an inner block."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-mem-eligible-lines"), DeclarationHandle.Create(Prefix + "mem_eligibleLines"),
                H("Mem eligible lines"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A geometrically eligible line comes from a two-dimensional subspace in the flat that avoids the focus and is contained in no inner block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-traces-eligible"), DeclarationHandle.Create(Prefix + "traces_eligible"),
                H("Traces eligible"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every actual trace of a beta-flat satisfies geometric eligibility."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-flat-traces-rigid"), DeclarationHandle.Create(Prefix + "flat_traces_rigid"),
                H("Flat traces rigid"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual traces equal the eligible isotropic lines if their point degrees agree and the small set of nonfocal points contains the support of their difference. The alternating form supplies the quadratic refinement for the trace trade."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-outside"), DeclarationHandle.Create(Prefix + "outside"),
                H("Outside"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exterior points are the nonzero ambient vectors outside the flat."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-neighborhood"), DeclarationHandle.Create(Prefix + "neighborhood"),
                H("Neighborhood"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The exterior neighbourhood of a flat point consists of the exterior points sharing an outer block with it."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-outside"), DeclarationHandle.Create(Prefix + "card_outside"),
                H("Card outside"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A five-dimensional subspace in dimension six has 32 exterior points."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-neighborhood-subset"), DeclarationHandle.Create(Prefix + "neighborhood_subset"),
                H("Neighborhood subset"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every member of the exterior neighbourhood lies outside the flat."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-neighborhood"), DeclarationHandle.Create(Prefix + "card_neighborhood"),
                H("Card neighborhood"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A flat point distinct from its focus has an exterior neighbourhood of size 16."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-card-nonfocal-in-flat"), DeclarationHandle.Create(Prefix + "card_nonfocal_in_flat"),
                H("Card nonfocal in flat"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("When the 22 foci lie in a beta-flat, precisely nine points of the flat are nonfocal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sectiongeometry-disjoint-neighborhood-of-focal"), DeclarationHandle.Create(Prefix + "disjoint_neighborhood_of_focal"),
                H("Disjoint neighborhood of focal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two neighbourhoods of a radical pair are disjoint if one member of the pair is focal and the focal functional rules out an outer block meeting both incidences."))),
                DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Paren(Formula f) => Seq(Left, Open, f, Right, Close);
    private static Formula For(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Paren(Seq(variable, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Instance(string name, params Formula[] args) =>
        Seq(OpenBracket, App(name, args), CloseBracket);

    private static Formula BoundStatement()
    {
        Formula v = FormulaDsl.Id("V");
        Formula k = FormulaDsl.Id("K");
        Formula b = App("ZMod", D(2));
        Formula inequality = Seq(D(4, 2), Sp, Le, App("card", App("nonfocal", k)));
        Formula dimension = Seq(App("finrank", b, v), Sp, Eq, Sp, D(6));
        return For(v, Named("Type"), Seq(Instance("AddCommGroup", v), Sp,
            Instance("Module", b, v), Sp, Instance("Fintype", v), Sp,
            dimension, Sp, Rightarrow, Sp, For(k, App("Section", v), inequality)));
    }
}
