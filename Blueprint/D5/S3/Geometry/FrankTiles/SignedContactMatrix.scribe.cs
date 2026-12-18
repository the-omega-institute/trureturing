using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class SignedContactMatrixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/SignedContactMatrix";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Folded spectral weights and equality of the signed and folded contact spectral radii.",
        H("Spectral weights and the signed core"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-radius-weight"),
                DeclarationHandle.Create(Module + ".exists_radius_weight"),
                H("A nonnegative spectral subeigenvector"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any nonempty finite-index real matrix A with nonnegative entries, there is a vector v ≥ 0 with some positive coordinate and realRadius(A)·v_i ≤ sum_j A_ij v_j for every i. Take coordinatewise moduli of a complex eigenvector at maximum eigenvalue modulus and use the triangle inequality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-weight"),
                DeclarationHandle.Create(Module + ".signedWeight"),
                H("Lift a weight by absolute displacement"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a folded vector v, signedWeight assigns v_i at each displacement with absolute height i+1 in the core and zero elsewhere."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-weight-nonneg"),
                DeclarationHandle.Create(Module + ".signedWeight_nonneg"),
                H("Nonnegative lifted weights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A nonnegative folded vector gives nonnegative weights everywhere on the integers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-weight-displacement"),
                DeclarationHandle.Create(Module + ".signedWeight_displacement"),
                H("Positive height evaluation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At a folded state’s positive displacement the lifted weight equals that state’s vector coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-weight-pos-mem-core"),
                DeclarationHandle.Create(Module + ".signedWeight_pos_mem_core"),
                H("Positive support in the signed core"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Whenever the lifted weight is positive, the displacement belongs to contactCoreStates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-folded-radius-weight"),
                DeclarationHandle.Create(Module + ".exists_folded_radius_weight"),
                H("A folded spectral weight on actual labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For k>0 some nonnegative folded weight v has a positive coordinate and its signed lift W obeys rho_k·W(s) ≤ the sum of W(3s+b-a) over the nine ordered digit pairs for every integer s. This lower row inequality suffices for the path law."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-core"),
                DeclarationHandle.Create(Module + ".SignedCore"),
                H("Signed state type"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The signed-core state type is the subtype of integers in contactCoreStates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("folded-contact-matrix"),
                DeclarationHandle.Create(Module + ".foldedContactMatrix"),
                H("Real folded matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The real folded matrix is the entrywise cast of the natural-valued forward contact count."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signed-contact-matrix"),
                DeclarationHandle.Create(Module + ".signedContactMatrix"),
                H("Real signed labelled matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The entry from signed core state s to signed core state t counts all ordered pairs (a,b) of digits with 3s+b-a=t."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fold-core"),
                DeclarationHandle.Create(Module + ".foldCore"),
                H("Fold by absolute height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each signed core state maps to its folded code, with height equal to its absolute integer displacement."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("fold-core-height"),
                DeclarationHandle.Create(Module + ".foldCore_height"),
                H("Exact folded height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The folded height of every signed core state equals its absolute displacement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("displacement-mem-core"),
                DeclarationHandle.Create(Module + ".displacement_mem_core"),
                H("Positive representative lies in the core"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Each folded code supplies its positive integer representative in contactCoreStates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-contact-pow-mul-vec-fold"),
                DeclarationHandle.Create(Module + ".signedContact_pow_mulVec_fold"),
                H("Intertwining all powers under folding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every n and real folded vector v, the nth signed matrix power applied to v composed with foldCore equals the nth folded matrix power applied to v and then evaluated at the folded state. The one-step identity counts both signs and the power identity follows by induction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-contact-radius-eq-contact-radius"),
                DeclarationHandle.Create(Module + ".signedContactRadius_eq_contactRadius"),
                H("Equality of the two spectral radii"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive k, the signed core and folded contact matrices have the same spectral radius. The power intertwining at the all-ones vector gives equality of row-sum norms in the two nonnegative matrices and Gelfand’s formula identifies their radii."))),
                DescribeRole.Theorem))));
}
