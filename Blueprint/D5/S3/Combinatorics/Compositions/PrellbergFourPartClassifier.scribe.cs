using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergFourPartClassifierDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergFourPartClassifier.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform finite-template and ribbon partition of the residual three-cut lattice.",
        H("Saturated four-point paths"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-part-cut"),
                DeclarationHandle.Create(Owner + "Cut"),
                H("Three integer coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cut has integer coordinates x, y and z."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-cut-lattice"),
                DeclarationHandle.Create(Owner + "Lattice"),
                H("The ordered cut lattice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inequalities are 0≤x≤y≤z≤L."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-residual"),
                DeclarationHandle.Create(Owner + "Residual"),
                H("The residual domain"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Put H=⌊L/2⌋. Remove the chains indexed by integers i with 0≤i≤H. "
                    + "Their three segments are (x,i,i) with 0≤x≤i, (i,i,z) with i<z≤L, "
                    + "and (i,y,L) with i<y≤i+4. For L≥8 divisible by four these are "
                    + "precisely the excluded vertices in the residual predicate."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-unit-step"),
                DeclarationHandle.Create(Owner + "Step"),
                H("A positive unit step"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A step increases exactly one of the three coordinates by one and preserves the other two."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-path-condition"),
                DeclarationHandle.Create(Owner + "Good"),
                H("The pointwise partition condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A selected path contains its source point, all four vertices belong to the given domain, "
                    + "the three successive steps are positive unit steps, and selection at any vertex "
                    + "returns the same ordered absolute path."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-path-selector"),
                DeclarationHandle.Create(Owner + "select"),
                H("The uniform path selector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At L=8 use the explicit base template. For L≥12 and x>0, take "
                        + "a=2⌊(x−1)/2⌋, M=L−a and h=H−a. Pair the layers x=a+1,a+2. "
                        + "The first interval in y,z starts at a+1 and has width B. "
                        + "When h>0 its width is eight if M is divisible by four and six otherwise. "
                        + "When h≤0 its width is four or two, respectively. Later intervals have width four.")),
                    Paragraph(Text(
                        "Inside the first interval use the template with the appropriate width and "
                        + "diagonal cutoff min(h,B) in a lower pair, or the upper template in an upper pair. "
                        + "The lower coincidence B=M at L=12, a=4 uses the special top template. "
                        + "For a later interval s+1 through s+4 in coordinates relative to a, "
                        + "if both y−a and z−a are in that interval use the template with cutoff "
                        + "max(0,min(4,h−s)). When y−a≤s use a straight four-point z-column. "
                        + "The last interval in a lower pair instead uses a y-chain at fixed x,z "
                        + "for 1≤y−x≤4, with the top correction point excluded.")),
                    Paragraph(Text(
                        "On x=0, z=L, use four-point y-chains beginning at "
                        + "y−((y−5) mod 4). On x=0, z<L, write c=y+z−L and let "
                        + "f(c)=max(2,2⌊(c+1)/2⌋). Let D(c) count the original beta numbers at least c, "
                        + "given by max(0,min(H−1,⌊(L−c)/2⌋)) plus "
                        + "max(0,min(L−2,⌊(L−1−c)/2⌋)−H+1) plus max(0,−c−L+2). "
                        + "Set b=f(c)+2(D(c)−(L−z)) and ν=c+((b−c) mod 4). "
                        + "For each d=ν−3,ν−2,ν−1,ν take row i=D(d)−(b−f(d))/2 "
                        + "with integer division and vertex (0,d+i,L−i)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("four-part-uniform-classifier"),
                DeclarationHandle.Create(Owner + "select_good"),
                H("The residual paths give disjoint coverage"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every integer L≥8 with L divisible by four and every residual point p, "
                        + "the path chosen by select satisfies the pointwise partition condition. "
                        + "Any two selected paths that intersect agree by selection at an intersection. "
                        + "Every residual point is on its own selected path.")),
                    Paragraph(Text(
                        "For the positive layers the classifier translates a finite local domain into "
                        + "the absolute lattice. The interval and pair inequalities prove that the "
                        + "local domain is recovered throughout the translated path. The fourteen finite "
                        + "templates, including the base and special top template, contain 109 paths "
                        + "with 436 vertices. The finite checks also cover the two straight-path shapes.")),
                    Paragraph(Text(
                        "In the zero layer the identity D(c)+f(c)/2=H+max(0,⌊(1−c)/2⌋) "
                        + "holds on the occupied contents 3−L≤c≤L−2. Thus a ribbon row at "
                        + "content d is H+max(0,⌊(1−d)/2⌋)−b/2. Adjacent contents change this "
                        + "row by zero or minus one, so the points are saturated. The source and "
                        + "every vertex recover the same b and ν. The integer-domain proofs apply "
                        + "at arbitrary admissible L."))),
                DescribeRole.Theorem))));
}
