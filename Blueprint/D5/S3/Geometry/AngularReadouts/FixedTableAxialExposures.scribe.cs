using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class FixedTableAxialExposuresDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much angular information survives when a laboratory must keep the same calibration at its starting and terminal exposures?",
        H("Two exposures under fixed address calibration"),
        Blocks(
            Paragraph(Text("Both routes start at the identity rotor and end at the axial rotors proportional to (1,t,0,0) and (1,s,0,0), for any finite real slopes. On each exposure the laboratory uses the same reference direction for the two routes and scans all nonzero directions. Each route has a probability table on the 64 bilateral Hamilton gates and keeps it for both exposures. The squared normalized overlap X between the transported signal and the reference yields click probability 8(1+3X−4X²)/15.")),
            Describe.Lean(DescribeId.Create("fixed-table-exposure-law"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/FixedTableAxialExposures.fixed_table_exposure_law"),
                H("Jointly attainable tolerances"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("J"), Open, F.Id("d"), Comma, F.Id("e"), Close, Sp, Leftrightarrow, Sp,
                    D(0), Le, Sp, F.Id("d"), Sp, Land, Sp, Max, Left, Open,
                    Frac, Grp(Tau, Minus, F.Id("d")), Grp(D(5)), Comma,
                    Frac, Grp(D(2), Tau), Grp(D(1,5)), Right, Close, Le, Sp, F.Id("e")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write v(t)=t²/(1+t²)² and τ=(4/3)|v(t)−v(s)|. The predicate J(d,e) asserts the existence of two nonnegative, unit-mass address tables whose total variation is at most d and whose absolute probability difference at each exposure is at most e in every direction. The displayed minimum is attained for all d≥0. At d≥τ/3 it settles at 2τ/15. Equal shape gives zero, including unequal slopes with equal shape.")),
                    Paragraph(Text("Let a,b be the positive-parity masses in the two tables. At the identity rotor the mean click probability on the four coordinate axes equals 2/5 for each positive-parity gate and 4/5 for each negative-parity gate. Thus the starting exposure gives (2/5)|a−b|≤e even for nonuniform weights inside either parity class. At the endpoint, subtract the mean on those axes from the mean on the four within-pair diagonals. The contrast difference is (2/5)(a−b)−(8/15)(v(t)−v(s)) and has magnitude at most 2e. These two constraints give the floor 2τ/15. The terminal single-exposure theorem also gives the budget-dependent bound (τ−d)/5.")),
                    Paragraph(Text("Use the actual endpoint matching tables from AxialAddressMinimax, mixing each into the uniform table with proportion λ. Their total variation is λτ and their terminal error is at most (1−λ)τ/5. At the identity the difference is at most (2/5)λτ in every direction. In homogeneous coordinates its angular factor is the sum of coordinate fourth powers minus twice all pairwise products of squared coordinates, divided by the squared sum of the squared coordinates. Its magnitude is at most one by nonnegativity. For τ>0 take λ equal to the smaller of d/τ and 1/3. At τ=0 the common uniform table works. The same pair therefore attains the larger of the two lower bounds.")),
                    Paragraph(Text("The rational waist slopes 144/745 and 65/756 give minimum error 2425135680/331500729121 when one optimizes over shared tables (d=0), and 1616757120/331500729121 once d reaches 4041892800/331500729121. Keeping the same tables at the common start leaves a positive gap even when the terminal exposure alone can be made blind. The source also derives a full-trajectory application under an endpoint-preserving, strictly increasing clock change that aligns the two normalized shape functions. Its positive terminal shapes, continuity, compatible initial plateaus and strict increase after the plateaus are additional hypotheses. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7343268795"))),
                DescribeRole.Theorem))));
}
