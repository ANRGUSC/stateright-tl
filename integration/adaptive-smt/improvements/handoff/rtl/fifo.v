// N-entry FIFO with one-hot pointers and an AND-OR read mux (no address decoder).
// A scoreboard follows one arbitrarily chosen ("marked") word through the FIFO.
module fifo #(parameter N = 4, W = 8, BUG = 0) (
    input clk, push, pop, mark, input [W-1:0] din);
  reg [N-1:0] wp, rp, tp;   // one-hot write / read / tracked slot
  reg full, tv;             // tv: a marked word is in flight
  reg [W-1:0] td;           // copy of the marked word
  initial begin wp = 1; rp = 1; tp = 0; full = 0; tv = 0; end

  wire empty = wp == rp && !full;
  wire do_push = push && (!full || BUG != 0);   // BUG: missing back-pressure
  wire do_pop = pop && !empty;
  wire [N-1:0] wp1 = {wp[N-2:0], wp[N-1]};
  wire [N-1:0] rp1 = {rp[N-2:0], rp[N-1]};
  wire start = do_push && mark && !tv;

  wire [W-1:0] rdata [0:N], tdata [0:N];
  assign rdata[0] = 0;
  assign tdata[0] = 0;
  genvar i;
  generate for (i = 0; i < N; i = i + 1) begin : slot
    reg [W-1:0] mem;
    always @(posedge clk) if (do_push && wp[i]) mem <= din;
    assign rdata[i+1] = rdata[i] | (mem & {W{rp[i]}});
    assign tdata[i+1] = tdata[i] | (mem & {W{tp[i]}});
  end endgenerate

  always @(posedge clk) begin
    if (do_push) wp <= wp1;
    if (do_pop) rp <= rp1;
    if (do_push && !do_pop) full <= wp1 == rp;
    else if (do_pop && !do_push) full <= 0;
    if (start) begin tv <= 1; tp <= wp; td <= din; end
    else if (do_pop && rp == tp) begin tv <= 0; tp <= 0; end
  end
  always @* begin
    assert (!tv || tdata[N] == td);                              // word intact in its slot
    assert (!(tv && do_pop && rp == tp) || rdata[N] == td);      // and delivered intact
  end
endmodule
